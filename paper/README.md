# Perfect-matching entropy on hexagonal and cubic diamond

[Manuscript PDF · 16 pages](../output/pdf/diamond.pdf) · [LaTeX source](short/main.tex) · [Proof guide](../RESEARCH.md) · [Lean verification](../lean/README.md)

The paper proves the strict entropy comparison by assembling a flow at a prescribed bottom trace and comparing the current for all minimizing heights.

| Section | Source |
| --- | --- |
| 1 | [Periodic diamond nets and the theorem](short/main.tex) |
| 2 | [A single wall of a cubic window](short/window.tex) |
| 3 | [Entropy at fixed mean occupations](bulk.tex) |
| 4 | [Surface comparison at a prescribed trace](short/surface.tex) |
| 5 | [Transport of a linear cutoff](short/local.tex) |
| 6 | [The common current and the corner contradiction](short/corner.tex) |
| A | [Shell patching and strictness](rigidity.tex) |
| B | [Angular rigidity](short/angles.tex) |
| C | [Verification scope and references](short/sources.tex) |

## Build the manuscript

Run this command from the repository root with Python 3.11 or later and pdfLaTeX on the path.

~~~sh
python3 -B scripts/build_papers.py
~~~

The [builder](../scripts/build_papers.py) runs three passes with shell escape disabled in a temporary directory. It checks the final log for warnings, missing characters and overfull boxes, then writes [output/pdf/diamond.pdf](../output/pdf/diamond.pdf).

To build manually, run pdfLaTeX from the [short](short) directory with [main.tex](short/main.tex) as the entry point. Keep the directory structure intact. The main file reads two sections and the [corner figure](figures/corner.pdf) from the parent directory. The bibliography is included. The TeX dependencies are the AMS packages, geometry, graphicx, xcolor and hyperref. Regenerating the figure is optional and requires ReportLab 4 for [figures.py](figures.py).

The two Lean proofs share the finite-window and mesh comparison. [ShortPatch.lean](../lean/ShortPatch.lean) checks the local algebra in Section 5. Appendix C and the [verification record](../lean/VERIFICATION.md) distinguish the analytic argument from the statements verified in Lean.
