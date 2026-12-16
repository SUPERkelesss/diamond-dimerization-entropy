# Verification record

16 December 2026 · [Instructions](README.md) · [Theorem queries](Audit.lean) · [Library audit](../scripts/audit_library.lean) · [Alternate proof audit](ShortAudit.lean)

## Environment and scope

The public source tree was checked under Arch Linux on WSL. The main build began without compiled project modules. It reused dependency checkouts and their caches. The release uses the Git revision of Mathlib in the Lake manifest. The Lean sources under this directory match the working research sources after normalization to LF line endings.

| Input | Version |
| --- | --- |
| Lean | `4.36.0-rc2`, commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a` |
| Mathlib | [`6da929dc62a7af33b577a22d4a01c08ddfd4f8f6`](https://github.com/leanprover-community/mathlib4/tree/6da929dc62a7af33b577a22d4a01c08ddfd4f8f6) |
| Accepted axioms | `propext`, `Classical.choice`, `Quot.sound` |

The following results concern this proof snapshot. They do not certify every analytic step of the two papers or establish an explicit numerical value for the entropy gap.

## Main library

The build completed 7,966 Lake jobs including dependency jobs. The project audit reported

~~~text
Library audit passed for 8388 declarations (6295 theorems) in 668 modules.
Passed 134 declaration audits, including both strict entropy theorems.
~~~

The library audit checks the project module count and transitive axiom dependencies, including those of automatically generated declarations. It also checks a concrete version of `Diamond.strict_matching_entropy` with the cardinality of perfect-matching subgraphs and denominator $4abh$. The 134 named checks are a separate list of type and axiom queries.

The release build used the following command in a directory with no project `.olean` files. The [fresh mode](../scripts/check_proof.py) also reproduces this setup in a temporary directory.

~~~sh
LEAN_NUM_THREADS=6 python3 -B scripts/check_proof.py --types --replay
~~~

After the audit, `leanchecker --fresh --verbose DiamondDimerizationEntropy` replayed the full main library and its imports into a fresh kernel environment. This checks the compiled declarations with the kernel implementation supplied by Lean.

## Alternate proof

~~~sh
python3 -B scripts/check_short.py --replay
~~~

The four proof modules compiled with warnings treated as errors. The term audit reported

~~~text
Project declarations: original 6393, alternate 6367, common 6335.
Passed. WeightedSquare dependencies: 18 in original, only avoid_level in alternate.
~~~

The counts include generated helpers, restricted to project declarations reachable from the rectangular comparison theorems. In the alternate proof, `Cylinder.avoid_level` states that a fixed horizontal line has measure zero. The proof uses no weighted-square vanishing theorem. The checker replayed `ShortPatch`, `ShortCurrent`, `ShortLeast` and `ShortStrict` individually against their respective imports.

The two proofs share the finite-window and mesh comparison leading to `Fast.attain`. The alternative uses the common current and a least height. The local cutoff calculations in `ShortPatch` are a separate check of the short paper. The one-wall argument, continuum transport and two-sided comparison in that paper remain open to direct mathematical review.

## Cross-check of exported proofs

~~~sh
LEAN_NUM_THREADS=4 python3 -B scripts/check_proof.py --cross-check
~~~

The 134 declarations in [Audit.lean](Audit.lean) and their transitive dependencies were exported once to a 570,325,263-byte file. The same export was accepted by all three checkers.

| Checker | Input | Result |
| --- | --- | --- |
| `leanchecker` | `--from-export` | Accepted |
| `lean4lean` | `--import` | Accepted |
| `nanoda_bin` | JSON configuration with the three permitted axioms | Accepted |

The export covers the selected main-library results. The separate modules for the alternate proof are covered by the replay above.

## Other reproducibility checks

* The transfer-matrix tests passed, including the direct counts for the selected small boxes listed in the [guide](../RESEARCH.md).
* The reflection test passed for both reading directions. Counts and probabilities used exact arithmetic. Logarithms were evaluated with 60 decimal digits of working precision.
* Both manuscripts compiled in three pdfLaTeX passes with the supplied figures. The final logs had no warnings, missing characters or overfull boxes. The full document has 29 pages and the short document has 16.

## Identifying the proof inputs

From the repository root the following command hashes the 681 input files in path order. The list includes all Lean files, four version and configuration files and the three audit files in `scripts`. It excludes generated dependencies, rendered PDFs and this document.

~~~sh
printf '%s\n' lean/*.lean lean/DiamondDimerizationEntropy/*.lean \
    lean/lakefile.toml lean/lake-manifest.json lean/lean-toolchain lean/mathlib-rev \
    scripts/audit_library.lean scripts/check_proof.py scripts/check_short.py |
    LC_ALL=C sort | xargs sha256sum | sha256sum
~~~

With LF line endings the expected SHA-256 digest is

~~~text
962eaab5ccf2cf517ac0e9dd5489a244e745223506f67e387962a993b603ecdf
~~~
