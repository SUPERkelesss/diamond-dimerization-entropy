# Perfect-matching entropy on the diamond nets

**Hexagonal diamond has strictly greater perfect-matching entropy per atom than cubic diamond under periodic boundary conditions.**

[Short paper · 16 pages](output/pdf/diamond-short.pdf) · [Full paper · 29 pages](output/pdf/diamond.pdf) · [Proof guide](RESEARCH.md) · [Lean verification](lean/README.md)

A perfect matching partitions the atoms into nearest-neighbour pairs. Each pair forms one dimer. Every matching has weight one. For horizontal periods $a,b$ and a common height of $2h$ layers, let $D_{\rm hex}$ and $D_{\rm cub}$ denote the two matching counts. Both graphs have $N=4abh$ atoms and each matching contains $2abh$ dimers. With natural logarithms,

$$
\lim_{\min(a,b,h)\to\infty}\frac{1}{4abh}
\log\frac{D_{\rm hex}(a,b,2h)}{D_{\rm cub}(a,b,2h)}
= s_{\rm hex}-s_{\rm cub}>0.
$$

The three lengths may grow at unrelated rates. The result gives the sign of the gap and an [eventual exponential lower bound](lean/DiamondDimerizationEntropy/UniformGrowth.lean) on the count ratio. The exponent and the minimum box size are existential.

## Where to start

| Review question | Source |
| --- | --- |
| How are the graphs and their matching counts defined? | [Nearest neighbours](lean/DiamondDimerizationEntropy/CrystalNearest.lean) · [Matchings](lean/DiamondDimerizationEntropy/MatchingCount.lean) |
| Where are the two limits and the strict inequality proved? | [Rectangular boxes](lean/DiamondDimerizationEntropy/Main.lean) · [Geometric quotients](lean/DiamondDimerizationEntropy/CrystalQuotient.lean) |
| Which part of the proof can be shortened? | [The common current](lean/ShortCurrent.lean) · [An alternative proof](lean/ShortStrict.lean) · [Dependency audit](lean/ShortAudit.lean) |
| What changes at an open boundary? | [A family with exactly one perfect matching](lean/DiamondDimerizationEntropy/CompleteCells.lean) |
| How do the papers relate to Lean? | [Proof guide](RESEARCH.md) · [Manuscript sources](paper/README.md) · [Verification record](lean/VERIFICATION.md) |

The geometric theorem allows separate sequences of translation quotients for the two crystals when the shortest nonzero period tends to infinity in each. Boundary conditions matter. Keeping any finite set of complete two-atom cells and deleting all edges leaving it gives exactly one matching in either net.

## Reproduce the proofs

Use Linux or WSL with Git, [elan](https://github.com/leanprover/elan) and Python 3.11 or later. The Lean toolchain and the Mathlib commit are pinned. From the repository root, run

~~~sh
(cd lean && lake exe cache get)
python3 -B scripts/check_proof.py --types
python3 -B scripts/check_short.py --replay
~~~

The first audit builds the library, checks the counting convention and inspects transitive axiom dependencies. The second checks the alternative proof and replays its proof modules against their imports. The [verification guide](lean/README.md) includes a fresh kernel replay and small, independent counting tests.

Both Lean proofs start from finite perfect-matching counts. They share a discrete comparison argument. The short paper also presents a continuum construction with a linear cutoff. Its local algebra is checked separately in [ShortPatch.lean](lean/ShortPatch.lean). The [proof guide](RESEARCH.md#what-the-short-proof-changes) identifies which steps still rely on the written argument.

## Provenance and review

The project owner posed the question and suggested adapting the [ice entropy argument](https://github.com/SUPERkelesss/ice-residual-entropy/tree/pub). OpenAI Codex developed the dimer derivations, manuscripts, Lean code and tests. Adapted modules acknowledge their sources. The formalization proves the one-edge matching result within this repository.

These materials are research drafts for independent review. Reports of a gap, an ambiguity in the graph model or a failed verification are welcome in [Issues](https://github.com/SUPERkelesss/diamond-dimerization-entropy/issues). Please include the commit and the theorem or page in question.
