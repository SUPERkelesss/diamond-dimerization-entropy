"""Exact checks for the periodic diamond dimers. Python 3.10+, no dependencies.

Run from the project root with python3 scripts/check_transfer.py.
A layer state lists slots left for horizontal matching. Rows are V, columns U.
"""
from functools import cache
from itertools import combinations


def neighbors(a, b, sign):
    return tuple(
        (x*b+y, ((x+sign) % a)*b+y, x*b+(y+sign) % b)
        for x in range(a) for y in range(b)
    )


def block(a, b, sign, size):
    """Minors of the horizontal biadjacency matrix, grouped by size."""
    adj = neighbors(a, b, sign)
    sets = list(combinations(range(a*b), size))
    ids = {sum(1 << i for i in row): index for index, row in enumerate(sets)}
    matrix = []
    for row in sets:
        counts = [0]*len(sets)

        def extend(i, taken):
            if i == size:
                counts[ids[taken]] += 1
                return
            for q in adj[row[i]]:
                if not (taken >> q) & 1:
                    extend(i+1, taken | (1 << q))

        extend(0, 0)
        matrix.append(counts)
    return sets, matrix


def transpose(m):
    return [list(row) for row in zip(*m)]


def mul(m, n):
    cols = transpose(n)
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in m]


def trace(m):
    return sum(row[i] for i, row in enumerate(m))


def traces(a, b):
    # At height 2r the two counts are tr((K^2)^r) and tr((K K^T)^r).
    total = [[0, 0] for _ in range(3)]
    for size in range(a*b+1):
        states, k = block(a, b, 1, size)
        kt = transpose(k)
        assert block(a, b, -1, size)[1] == kt
        c, h = mul(k, k), mul(k, kt)
        if size == 2 and min(a, b) >= 3:
            x, y = states.index((0, b)), states.index((0, 1))
            left, right = h[x][y], mul(kt, k)[x][y]
            assert (left, right) == (4, 2), (left, right)
            print(f"{a}x{b} two-slot Gram entries: {left}, {right}")
        for which, mat in enumerate((c, h)):
            power = mat
            for r in range(3):
                if r:
                    power = mul(power, mat)
                total[r][which] += trace(power)
    return total


def direct(a, b, signs):
    """Independent count on the whole graph. No transfer or flux decomposition."""
    n = a*b*len(signs)
    rows = []
    for z, s in enumerate(signs):
        for x in range(a):
            for y in range(b):
                slots = [((k % len(signs))*a+i % a)*b+j % b for i, j, k in
                         [(x, y, z), (x+s, y, z), (x, y+s, z), (x, y, z+1)]]
                rows.append(sum(1 << i for i in slots))

    @cache
    def visit(taken):
        if taken.bit_count() == n:
            return 1
        free = rows[taken.bit_count()] & ~taken
        ways = 0
        while free:
            bit = free & -free
            ways += visit(taken | bit)
            free ^= bit
        return ways

    count = visit(0)
    visit.cache_clear()
    return count


if __name__ == "__main__":
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        for r, (dc, dh) in enumerate(traces(a, b), start=1):
            h = 2*r
            assert dc <= dh
            if min(a, b) >= 3:
                assert dc < dh
            checked = a*b*h <= 18
            if checked:
                assert direct(a, b, [1]*h) == dc
                assert direct(a, b, [1, -1]*r) == dh
            print(f"{a}x{b}x{h}  N={2*a*b*h:2d}  Dc={dc}  Dh={dh}"
                  + ("  direct OK" if checked else ""))
