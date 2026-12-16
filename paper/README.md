# Manuscripts and figures

[Short PDF](../output/pdf/diamond-short.pdf) · [Full PDF](../output/pdf/diamond.pdf) · [Proof guide](../RESEARCH.md) · [Formal verification](../lean/README.md)

Both manuscripts compare the entropy per atom for the two periodic diamond nets. The short paper is a convenient first reading. The full paper gives the quantitative window estimates, the height uniqueness argument and a stationary reflection appendix.

| Topic | Short paper | Full paper |
| --- | --- | --- |
| Model and theorem | [Section 1](short/main.tex) | [Section 1](model.tex) |
| Finite windows and openings | [Section 2](short/window.tex) | [Sections 2](cuts.tex) [and 3](reflection.tex) |
| Entropy at fixed occupations | [Section 3](bulk.tex) | [Section 4](bulk.tex) |
| Prescribed bottom traces | [Section 4](short/surface.tex) | [Section 5](surface.tex) |
| Local replacement | [Section 5](short/local.tex) | [Section 6](local.tex) |
| Corner and sign contradiction | [Section 6](short/corner.tex) | [Sections 7](corner.tex) [and 8](finish.tex) |
| Shell patching and strictness | [Appendix A](rigidity.tex) | [Appendix A](rigidity.tex) |
| Angular rigidity | [Appendix B](short/angles.tex) | [Appendix B](angles.tex) |
| Further details | [Verification scope](short/sources.tex) | [Stationary reflection](stationary.tex) · [Verification scope](sources.tex) |

The short paper imports [bulk.tex](bulk.tex), [rigidity.tex](rigidity.tex) and the [corner figure](figures/corner.pdf) from the full paper. Keep the directory structure intact when copying the sources.

## Build both PDFs

From the repository root, with Python 3.11 or later and pdfLaTeX on the path, run

~~~sh
python3 -B scripts/build_papers.py
~~~

The [builder](../scripts/build_papers.py) uses a temporary directory and runs three passes for each document with shell escape disabled. It checks the final logs for warnings, missing characters and overfull boxes, then writes both files to [output/pdf](../output/pdf). The TeX dependencies are the AMS packages, geometry, graphicx, xcolor and hyperref. Both bibliographies are included in the sources.

To edit a manuscript directly, use [diamond.tex](diamond.tex) from this directory or [main.tex](short/main.tex) from the short subdirectory. The vector figures are included. Regenerating them is optional and requires ReportLab 4 for [figures.py](figures.py).

The two formal proofs share the discrete finite-window construction. The one-wall reduction and the continuum cutoff appear in the short manuscript. [ShortPatch.lean](../lean/ShortPatch.lean) checks the local algebra of that cutoff. See the [verification record](../lean/VERIFICATION.md) for the exact scope of each check.
