# Checking the Lean proofs

[Overview](../README.md) · [Proof guide](../RESEARCH.md) · [Verification record](VERIFICATION.md) · [Library imports](DiamondDimerizationEntropy.lean)

The main library and the alternate proof both start with finite graphs. In [MatchingCount.lean](DiamondDimerizationEntropy/MatchingCount.lean), `D G` is the cardinality of the type of perfect-matching subgraphs of `G`.

All project names below are relative to `DiamondDimerizationEntropy`. Some names retain the stacking labels `Ih` and `Ic` from the ice project. Their definitions in this library use perfect matchings.

## Public statements

| Declaration | Scope |
| --- | --- |
| [Crystal.strict_geometric_entropy](DiamondDimerizationEntropy/CrystalQuotient.lean) | Nearest-neighbour graphs in Euclidean coordinates. Each crystal can have its own expanding sequence of translation quotients. The denominator is the number of vertices. |
| [Translation.strict_quotient_entropy](DiamondDimerizationEntropy/TranslationStrict.lean) | The corresponding statement in integer coordinates, with one layer per cubic period and two per hexagonal period. |
| [Diamond.strict_matching_entropy](DiamondDimerizationEntropy/Main.lean) | Both limits and their strict order for a common height of $2h$ layers. The periods $a,b,h$ grow independently. |
| [Diamond.positive_log_ratio](DiamondDimerizationEntropy/Main.lean) | Positive limit of the log ratio divided by $4abh$. |
| [Diamond.uniform_growth](DiamondDimerizationEntropy/UniformGrowth.lean) | Existence of a positive exponential rate and a uniform size threshold for common boxes. |
| [ThermodynamicLimit.sIc_lt_sIh](DiamondDimerizationEntropy/StrictEntropy.lean) | Strict comparison of the two defined real numbers. The contradiction is in `DimerPlane.impossible`. |
| [ShortStrict.strict_matching_entropy](ShortStrict.lean) | The rectangular theorem obtained by comparing currents and using least minimizers. |
| [CompleteCells.count_one and open_limit](DiamondDimerizationEntropy/CompleteCells.lean) | Unique matching for a finite set of complete cells after deleting exiting edges, with zero entropy along open cubes. |

## First run

Use a 64-bit Linux environment or WSL with Git, Python 3.11 or later, and [elan](https://github.com/leanprover/elan). The Python verification scripts use the standard library. Run all commands from the repository root.

~~~sh
(cd lean && lake exe cache get)
python3 -B scripts/check_proof.py --types
python3 -B scripts/check_short.py --replay
~~~

The initial cache command fetches dependencies for the [pinned toolchain](lean-toolchain) and [manifest](lake-manifest.json). Mathlib is a Git dependency fixed in [lakefile.toml](lakefile.toml). The audit checks the checkout against [mathlib-rev](mathlib-rev). A separate checkout of the ice project is unnecessary.

For a library build alone, use `(cd lean && lake build)`. The alternate proof lives in separate files beside the library root. The second Python script above compiles them into a temporary directory, checks their dependencies and optionally replays the four proof modules. To examine the main statements interactively after the library build, open [Audit.lean](Audit.lean) in a Lean editor or run

~~~sh
(cd lean && lake env lean Audit.lean)
~~~

For example, the following queries display the definition, statement and axiom dependencies.

~~~lean
import DiamondDimerizationEntropy
open DiamondDimerizationEntropy

#print D
#check Diamond.strict_matching_entropy
#check Crystal.strict_geometric_entropy
#print axioms Diamond.strict_matching_entropy
#print axioms Crystal.strict_geometric_entropy
~~~

## What the scripts check

[check_proof.py](../scripts/check_proof.py) builds the library. [audit_library.lean](../scripts/audit_library.lean) checks the rectangular statement with the count written explicitly as `Nat.card {M : G.Subgraph // M.IsPerfectMatching}` and the denominator as $4abh$. It inspects every declaration in the imported project modules for transitive axiom dependencies. Then the Python script pairs each type query with the corresponding axiom query and requires the main results to be present.

[check_short.py](../scripts/check_short.py) checks [ShortPatch](ShortPatch.lean), [ShortCurrent](ShortCurrent.lean), [ShortLeast](ShortLeast.lean) and [ShortStrict](ShortStrict.lean) with warnings treated as errors. [ShortAudit](ShortAudit.lean) checks the expanded statement and follows constants in the proof terms. It requires the mesh comparison, the common current, least-solution selection and the joint limits. It rejects use of the original strict inequality, the height uniqueness theorem and the weighted-square proof. The original theorem serves as a positive control for these exclusions.

## Stronger checks

To rebuild every project module from source in a temporary directory and replay the entire main library and its imports in a fresh Lean kernel environment, use

~~~sh
LEAN_NUM_THREADS=6 python3 -B scripts/check_proof.py --fresh --replay
~~~

The dependency checkouts and their caches are reused. The fresh directory starts without project `.olean` files. The replay uses the kernel implementation supplied with Lean. Its scope is the main library. The alternate modules have their own command above.

For a second check of the selected declarations and all their dependencies, use

~~~sh
LEAN_NUM_THREADS=4 python3 -B scripts/check_proof.py --cross-check
~~~

This command requires `leanexport`, `leanchecker`, `lean4lean` and `nanoda_bin` on the Lake environment path. It writes one temporary export and checks it with all three checkers. The nanoda configuration permits only `propext`, `Classical.choice` and `Quot.sound`, and requires the output to include five public results. The export and its working data can be large.

## Independent finite tests

~~~sh
python3 -B scripts/check_transfer.py
python3 -B scripts/check_reflection.py
~~~

The [transfer test](../scripts/check_transfer.py) constructs both one-layer matrices, compares traces and checks selected boxes by direct enumeration. The [reflection test](../scripts/check_reflection.py) tests the full paper's resampling estimates on a fixed $2\times4$ cross-section, with both reading directions. It uses exact counts and rational probabilities, and evaluates logarithms separately with decimal arithmetic. These finite checks illustrate the proof mechanisms. The limiting strict inequality is proved in Lean.
