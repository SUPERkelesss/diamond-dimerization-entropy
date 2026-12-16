"""Independent finite test of the window comparison at m=1, both reading directions.

Combinatorial counts, probability tables and squared moments use exact
rational arithmetic. Entropies use Decimal logarithms for diagnostics.
The test does not certify a numerical lower bound on the limiting gap.
Run from the project root with Python 3.11 or later.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product

from check_transfer import block, mul, trace, transpose

# The finite layer is a 2 x 4 torus, tiled by four disjoint 1 x 2 windows.
A, B = 2, 4
SLOTS = tuple(product(range(A), range(B)))
WINDOW = ((0, 0), (0, 1))
DIRECTIONS = ((0, 0), (1, 0), (0, 1))
MASKS = tuple(range(1 << len(WINDOW)))


def mask(sites, domain=SLOTS):
    return sum(1 << domain.index(v) for v in sites)


def step(v, direction, sign, periodic):
    x, y = (a + sign * b for a, b in zip(v, DIRECTIONS[direction]))
    return (x % A, y % B) if periodic else (x, y)


def fillings(sites, sign, periodic):
    """Choose outgoing objects first. Uncovered U sites have a bottom bit
    or, on a free window, an incoming side stub. A choice of -1 is vertical.
    """
    for row in product(range(-1, 3), repeat=len(sites)):
        sends = {v: d for v, d in zip(sites, row) if d >= 0}
        images = {step(v, d, sign, periodic) for v, d in sends.items()}
        if len(images) != len(sends):
            continue
        uncovered = [u for u in sites if u not in images]
        incoming = [
            [-1] + [d for d in range(1, 3) if step(u, d, -sign, periodic) not in sites]
            for u in uncovered
        ]
        for choice in product(*incoming):
            entry = {u for u, d in zip(uncovered, choice) if d < 0}
            exit_mask = {v for v, d in zip(sites, row) if d < 0}
            is_in = {(u, d) for u, d in zip(uncovered, choice) if d >= 0}
            internal = []
            is_out = set()
            for v, d in sends.items():
                u = step(v, d, sign, periodic)
                if v in WINDOW:
                    (internal.append if u in WINDOW else is_out.add)((v, d))
                elif u in WINDOW:
                    is_in.add((u, d))
            e = (mask(exit_mask.intersection(WINDOW), WINDOW), frozenset(is_out), frozenset(is_in))
            x = mask(entry.intersection(WINDOW), WINDOW)
            yield mask(entry, sites), mask(exit_mask, sites), x, e, tuple(internal)


def matrix_data(sign, height):
    """T uses occupied incoming rows and occupied outgoing columns.
    Layers in check_transfer use unoccupied V rows and unoccupied U columns.
    """
    completion, one = {}, {}
    dc = dh = 0
    for k in range(len(SLOTS) + 1):
        states, layer = block(A, B, sign, k)
        ids = [(1 << len(SLOTS)) - 1 - sum(1 << i for i in s) for s in states]
        t = transpose(layer)
        rest = t
        for _ in range(height - 2):
            rest = mul(rest, t)
        dc += trace(mul(t, rest))
        gram = mul(t, layer)
        h = gram
        for _ in range(height // 2 - 1):
            h = mul(h, gram)
        dh += trace(h)
        for i, x in enumerate(ids):
            for j, y in enumerate(ids):
                if t[i][j]:
                    one[x, y] = t[i][j]
                    completion[x, y] = rest[j][i]
    return one, completion, dc, dh


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def log_ratio(a, b):
    return dec(Q(a, b)).ln()


def check(sign, height):
    Z = defaultdict(Counter)
    for _, _, x, e, _ in fillings(WINDOW, sign, False):
        Z[e][x] += 1
    one, rest, dc, dh = matrix_data(sign, height)
    actual = Counter()
    entrance = Counter()
    single = Counter()
    kernel = defaultdict(Counter)
    by_inside = defaultdict(Counter)
    for X, Y, x, e, inside in fillings(SLOTS, sign, True):
        actual[X, Y] += 1
        c = rest[X, Y]
        if not c:
            continue
        entrance[X] += c
        single[e] += c
        kernel[X][e] += c
        by_inside[X, x, e][inside] += c
    assert actual == one and sum(entrance.values()) == dc
    assert sum(single.values()) == dc
    for (_, x, e), counts in by_inside.items():
        assert len(counts) == Z[e][x] and len(set(counts.values())) == 1

    # The two halves are sampled independently conditional on the full X.
    original = defaultdict(Counter)
    plane = Counter()
    for X, ke in kernel.items():
        x = X & 3
        plane[x] += Q(entrance[X], dc)
        assert sum(ke.values()) == entrance[X]
        for e, ce in ke.items():
            for f, cf in ke.items():
                original[e, f][x] += Q(ce * cf, dc * entrance[X])
    assert sum(sum(row.values()) for row in original.values()) == 1
    assert all(sum(row[x] for row in original.values()) == plane[x] for x in MASKS)

    # Separate the diagonal contribution, and test all 16 choices F in {1,2}^4.
    post, diag = Counter(), Counter()
    deficit = Decimal()
    changed = 0
    for (e, f), row in original.items():
        prob = sum(row.values())
        count = sum(Z[e][x] * Z[f][x] for x in MASKS)
        assert count > 0
        if e == f:
            assert prob >= Q(single[e], dc)**2
        for x in MASKS:
            fraction = Q(Z[e][x] * Z[f][x], count)
            new = prob * fraction
            post[x] += new
            if e == f:
                diag[x] += Q(single[e], dc)**2 * fraction
            if new != row[x]:
                changed += 1
            if row[x]:
                assert new > 0
                deficit += dec(row[x]) * log_ratio(row[x], new)
    assert sum(post.values()) == 1 and all(diag[x] <= post[x] for x in MASKS)
    assert set(single).issubset(Z.keys())
    assert all((e, e) in original for e in single)
    z1 = sum(sum(values.values()) for values in Z.values())
    for F in product((1, 2), repeat=len(MASKS)):
        lower, after, before = (sum(p[x] * F[x]**2 for x in MASKS) for p in (diag, post, plane))
        ze = min(sum(F[x] * Z[e][x] for x in MASKS) for e in single)
        assert Q(ze, z1)**2 / len(MASKS) <= lower <= after
        assert 2 * dec((after - before)**2 / max(F)**4) <= deficit + Decimal("1e-45")

    # Numerical tests of the chain rule and KL budget, in nats.
    hmask = -sum(dec(Q(c, dc)) * log_ratio(c, dc) for c in entrance.values())
    hslab = -sum(dec(Q(one[X, Y] * c, dc)) * log_ratio(c, entrance[X])
                 for (X, Y), c in rest.items() if c)
    bound = 2 * Decimal(dh).ln() / height - 2 * hslab
    coarse = 2 * (log_ratio(dh, dc) + hmask) / height
    tiles = len(SLOTS) // len(WINDOW)
    tol = Decimal("1e-45")
    assert -tol <= tiles * deficit <= bound + tol and bound <= coarse + tol
    assert changed > 0 and deficit > 0
    print(f"sign={sign:+d} H={height} Dc={dc} Dh={dh} exteriors={len(single)} "
          f"changed_entries={changed} KL={deficit:.10g} "
          f"tiles*KL={tiles * deficit:.10g} budget={bound:.10g}")
    return dc, dh, deficit


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 60
        for H in (4, 6):
            positive = check(1, H)
            negative = check(-1, H)
            assert positive[:2] == negative[:2]
            assert abs(positive[2] - negative[2]) <= Decimal("1e-45")
    print("Exact combinatorial and probability checks passed. Entropy checks use 60 digits.")
