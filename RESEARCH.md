# From finite matchings to a strict entropy gap

[Overview](README.md) · [Short paper](output/pdf/diamond-short.pdf) · [Full paper](output/pdf/diamond.pdf) · [Formal verification](lean/README.md)

The main difficulty is to prove that the logarithm of the count ratio grows **linearly in the number of atoms with a positive coefficient**. The following exact counts illustrate why a few small boxes cannot settle the question. They can be reproduced with [check_transfer.py](scripts/check_transfer.py).

| Horizontal periods | Layers | Atoms | Cubic matchings | Hexagonal matchings |
| --- | ---: | ---: | ---: | ---: |
| 2 by 2 | 2 | 16 | 272 | 272 |
| 2 by 3 | 2 | 24 | 2,436 | 2,736 |
| 3 by 3 | 2 | 36 | 61,192 | 85,600 |
| 3 by 3 | 4 | 72 | 973,845,064 | 993,712,384 |

The proof assumes the reverse weak inequality. It derives a sign constraint on a current integrated over a thin strip. A particular boundary profile forces the opposite sign. This guide follows the Lean proof and identifies where the manuscripts take different routes.

## 1. Which graphs are counted?

Label the two atoms in a cell by $U(i,j,k)$ and $V(i,j,k)$. The horizontal coordinates are integers modulo $a,b$, and $k$ runs through the layers. The neighbours of $V(i,j,k)$ are

$$
U(i,j,k),\quad U(i+\sigma_k,j,k),\quad
U(i,j+\sigma_k,k),\quad U(i,j,k+1).
$$

Cubic diamond uses $\sigma_k=1$. Hexagonal diamond uses $\sigma_k=(-1)^k$. The periodic boxes close without a horizontal shift. Each edge has weight one. A perfect matching chooses exactly one incident edge per vertex.

The geometric construction uses integer triples $(X,Y,Z)$ for the two sites,

$$
U=(3i+r(k),3j+r(k),4k),\qquad
V=(3i+r(k+1),3j+r(k+1),4k+1),
$$

with $r(k)=k$ for the cubic crystal and $r(k)=k\bmod 2$ for the hexagonal crystal. A displacement $(x,y,z)$ has squared length $[8(x^2+xy+y^2)+3z^2]/27$. The [metric calculation](lean/DiamondDimerizationEntropy/CrystalGeometry.lean) and [nearest-neighbour classification](lean/DiamondDimerizationEntropy/CrystalNearest.lean) identify exactly the four unit-distance bonds above. [Crystal.periodic_eq](lean/DiamondDimerizationEntropy/CrystalQuotient.lean) transports this description to the quotient graphs.

[Network.matchingEquiv](lean/DiamondDimerizationEntropy/MatchingCount.lean) relates labelled edge choices to Mathlib perfect-matching subgraphs when the bonds are distinct. For the rectangular graphs, $a,b>1$ and $2h$ layers with $h>0$ suffice. [DiamondGraphs](lean/DiamondDimerizationEntropy/DiamondGraphs.lean) checks the number of vertices and positivity of the counts. Manuscript formulas involving $P$ use two-atom cells, so $P=2s$.

## 2. The limits and the weak comparison

The [rewiring bound](lean/DiamondDimerizationEntropy/Rewire.lean) controls the change in log count by $r\log 2$ for $r$ reconnected bonds under the specified transitivity and edge-class hypotheses. Open the bonds, put a price on the difference between paired endpoint occupations and use symmetry to cancel the expected price. The key estimate loses at most a factor two per join. Comparing common multiples of rectangular boxes gives [joint convergence](lean/DiamondDimerizationEntropy/ThermodynamicLimit.lean), with no aspect-ratio assumption.

A vertical mask records the sites occupied between layers. Write $K$ for the one-layer count matrix of a positive layer. Reversal gives its transpose. The [trace formulas](lean/DiamondDimerizationEntropy/TorusCount.lean) are

$$
D_{\rm cub}=\operatorname{tr}(K^{2h}),\qquad
D_{\rm hex}=\operatorname{tr}((KK^{\mathsf T})^h).
$$

A [matrix norm bound](lean/DiamondDimerizationEntropy/BulkRigidity.lean) yields $s_{\rm cub}\le s_{\rm hex}$. Assume henceforth $s_{\rm hex}\le s_{\rm cub}$.

## 3. From a window to a surface comparison

In the cubic torus, resampling many disjoint windows would increase entropy if all common boundary conditions had a persistent local mismatch. The matrix norm bound limits this gain. [WindowGain](lean/DiamondDimerizationEntropy/WindowGain.lean) and [WindowLimit](lean/DiamondDimerizationEntropy/WindowLimit.lean) turn the entropy budget into a selection of walls. Switching alternating components bounds the cost of [punctures](lean/DiamondDimerizationEntropy/Puncture.lean) and [cuts](lean/DiamondDimerizationEntropy/CayleyCut.lean).

The result is [CubicWindow.finite_test](lean/DiamondDimerizationEntropy/WindowDomination.lean). For a positive function $f$ on bottom masks it bounds the square of a fixed-wall weighted count by a controlled multiple of the two free counts with fields $f$ and its inversion. This step uses finite graphs. Appendix C of the full paper gives a separate stationary reflection argument.

Pass to [upper](lean/DiamondDimerizationEntropy/MeshUpper.lean) and [lower](lean/DiamondDimerizationEntropy/MeshLower.lean) bounds on a mesh. [Mesh.rules](lean/DiamondDimerizationEntropy/MeshRules.lean) combines the comparison of constant signs with submodularity from two replicas. [Mesh.switch_surface](lean/DiamondDimerizationEntropy/SwitchSurface.lean) handles reversal of an initial band. A [slowly varying field](lean/DiamondDimerizationEntropy/SlowStage.lean) and a [local replacement](lean/DiamondDimerizationEntropy/LocalComparison.lean) isolate the response to this switch.

## 4. The observed current

Let $a_i$ be the four mean occupations, with $a_i\ge0$ and $\sum_i a_i=1$. In a positive layer put $p=a_3$, $j=a_1-a_2$. At fixed $(p,j)$ the remaining freedom is

$$
0\le a_0\le 1-p-|j|,\qquad
a_1=\frac{1-p-a_0+j}{2},\qquad
a_2=\frac{1-p-a_0-j}{2}.
$$

[Strictness of the bulk entropy](lean/DiamondDimerizationEntropy/GibbsStrict.lean) away from common simplex edges gives a [unique optimal occupation](lean/DiamondDimerizationEntropy/DimerOptimizer.lean) $A(p,j)$ for $a_0$. The [projected cost](lean/DiamondDimerizationEntropy/DimerDensity.lean) $F(p,j)$ is convex on the triangle $p\ge0$, $p+|j|\le1$. Its only nontrivial affine segments lie on the sloping sides. The [honeycomb face](lean/DiamondDimerizationEntropy/DimerLift.lean) supplies the boundary estimate at $p=0$.

Represent the slope by $(p,j)=(H_x,-H_z)$ on a half-cylinder of horizontal period one and increment $1/4$. The response is

$$
I_t(H)=\int_0^t\int_0^1 \left(\frac14-A(H_x,-H_z)\right)\,dx\,dz.
$$

[Fast.attain](lean/DiamondDimerizationEntropy/FastAttain.lean) supplies a minimizing height with $I_{1/i}\le0$ for each positive odd $i$ under the assumed ordering. The height may initially depend on $i$. The [secant inequality](lean/DiamondDimerizationEntropy/TriangleSecant.lean) preserves the slope constraints in the limit. [Discrete recovery](lean/DiamondDimerizationEntropy/FastRecovery.lean) and [bottom matching](lean/DiamondDimerizationEntropy/FastMatch.lean) ensure that the minimization and the observation refer to the prescribed trace.

## What the short proof changes

The original formal proof uses [uniqueness of the height](lean/DiamondDimerizationEntropy/HeightUnique.lean). The alternate proof separates two tasks.

* **Compare currents.** The midpoint of two minimizers with the same bottom is optimal. The nonnegative convexity gap vanishes almost everywhere. Wherever the slopes differ, both lie on a common sloping side. There $0\le A\le1-p-|j|=0$. Thus [ShortCurrent](lean/ShortCurrent.lean) identifies the observed current almost everywhere and transfers every strip bound to any minimizer.
* **Order heights.** The minimizers form a compact set after fixing the bottom. Pointwise minimum and maximum redistribute the gradients and preserve the sum of the energies. [ShortLeast](lean/ShortLeast.lean) obtains a pointwise least minimizer and proves comparison for ordered bottom data. Translations preserve the least solution on repeated periods. Reflection gives the upper bounds needed at the two midpoints.

[ShortStrict](lean/ShortStrict.lean) uses these results for the same finite-graph theorem. [ShortAudit](lean/ShortAudit.lean) traverses proof terms to exclude dependence on the original strict inequality and the weighted-square argument for height uniqueness.

The [short paper](paper/short/main.tex) also simplifies the analytic argument before the height problem. One most probable exterior suffices in a fixed window. The [fixed-trace comparison](paper/short/surface.tex) allows a change of stacking at the entire modified bottom. The [linear cutoff](paper/short/local.tex) uses the conserved flow $(1-p,-j,\sigma a_0)$ and corrects all horizontal occupations proportionally, so zero entries remain zero. Applying the replacement in both directions gives equality of scalar excess costs. In the continuum argument, taking the applied field to zero from both signs gives $I_t=0$ for all $t>0$ under the assumed ordering.

[ShortPatch](lean/ShortPatch.lean) checks the local constraints, price and error bounds, matching at the top and the divergence algebra. The single-wall reduction, continuum transport and two-sided excess comparison remain written arguments. Both formal proofs use the discrete steps in Sections 3 and 4 above.

## 5. The corner contradiction

Start with $\min(x,0)$ on $[-1/4,3/4]$, extended with increment $1/4$. Rescale about the corner. Order under integer dilations and [angular rigidity](paper/short/angles.tex) produce a [small-scale barrier](lean/DiamondDimerizationEntropy/CornerLimit.lean). On a short interval replace the trace by its minimum with $x/2-\rho/24$. Comparison with the plane $x/2-\rho/24-5z/12$ forces a mean vertical drop of at least $5/12$ above the inserted segment.

Subtracting $(p-1/4)/3$ from the observed current leaves its strip integral unchanged. The resulting expression $(1-p)/3-A$ is at least $j-2(1-p)/3$. On the inserted segment the bottom has slope $1/2$, so the limiting lower average is at least $5/12-1/3=1/12$. The extreme-slope segments have nonnegative limiting lower contributions. The inserted length is $\rho/6$. Consequently the paper obtains

$$
\liminf_{t\downarrow0}\frac{I_t(H)}{t}\ge \frac{\rho}{72}>0.
$$

[StripFlux.estimate](lean/DiamondDimerizationEntropy/StripSign.lean) gives the corresponding finite-depth inequality. Taking $t=1/i$ for a sufficiently large odd $i$ contradicts the nonpositive observation. This proves [strict separation](lean/DiamondDimerizationEntropy/StrictEntropy.lean). The constant $\rho/72$ bounds an auxiliary response. The size of the entropy gap remains undetermined.

## 6. Periods and boundary conditions

For general translation quotients, [QuotientChart](lean/DiamondDimerizationEntropy/QuotientChart.lean) constructs local coordinates with a vanishing fraction of bad points. [TranslationShear](lean/DiamondDimerizationEntropy/TranslationShear.lean) uses them on a product of two quotients to compare each graph to copies of the other. The rewiring error per atom vanishes as both shortest periods tend to infinity. Comparing to rectangular boxes yields the [general limit](lean/DiamondDimerizationEntropy/TranslationLimit.lean). The [seam estimate](lean/DiamondDimerizationEntropy/TranslationSeam.lean) gives a finite error bound when a choice of representatives and the number of crossing bonds are known.

For an open sample made of complete cells, a matching defines a permutation of the cells. The layer index never decreases along a selected bond. Invariance of its sum under the permutation forces each bond to stay in its own layer. The same argument with $\sigma_k(i+j)$ rules out both nonzero horizontal shifts. Only the within-cell matching remains. [CompleteCells.count_one](lean/DiamondDimerizationEntropy/CompleteCells.lean) proves this for any finite set of complete cells and any stacking sequence. Other surface terminations require their own analysis.
