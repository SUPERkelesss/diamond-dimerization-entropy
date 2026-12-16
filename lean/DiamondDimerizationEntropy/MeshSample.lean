module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSample.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshTile

/-! Convolution in the sheared coordinates preserves every horizontal
matching equation. Incoming values use the phase before the layer
and outgoing values the phase after it. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset
open PairGraph (domain Tilt)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G]

def sample (x y : G) (P : ℕ) (σ : ℕ → Bool) (K : G → ℝ) (k : ℕ)
    (f : Raw → Tilt) (z : G) :=
  weighted (square P) (fun p => K (z-coord x y σ k p)) f

def outgoing (x y : G) (P : ℕ) (σ : ℕ → Bool) (K : G → ℝ) (A : Rows) (k : ℕ) :=
  sample x y P σ K (k+1) (fun p => A k p false)

def incoming (x y : G) (P : ℕ) (σ : ℕ → Bool) (K : G → ℝ) (A : Rows) (k : ℕ) :=
  sample x y P σ K k (fun p => A k p true)

variable {P H : ℕ} {σ : ℕ → Bool} {A : Rows} {x y : G} {K : G → ℝ}

theorem aligned (a : Torus σ H P A) (c : Chart x y P) (K : G → ℝ)
    {k : ℕ} (hk : k < H) (z : G) (j : Fin 3) :
    outgoing x y P σ K A k z j.castSucc =
      incoming x y P σ K A k (z+jump x y (σ k) j) j.castSucc := by
  let u := jump x y (σ k) j
  let f := fun p => K (z+u-coord x y σ k p) * A k p true j.castSucc
  have cyc : Cycle P f := by intro v p; simp only [f,c.cycle σ k v p,a.cycle k v p]
  change _ = 𝔼 p ∈ square P, f p
  rw [← shift_avg cyc (hop (σ k) j)]
  refine expect_congr rfl fun p _ => ?_
  simp only [f,u,coord_edge,a.hor k hk p j,add_sub_add_right_eq_sub]

variable [Fintype G] {ε : ℝ} {f : Raw → Tilt}

theorem sample_mem (h : Kernel x y ε K) (c : Chart x y P) (hp : 0 < P)
    (σ : ℕ → Bool) (k : ℕ) (hf : ∀ p ∈ square P, f p ∈ domain) (z : G) :
    sample x y P σ K k f z ∈ domain :=
  (h.chart c hp σ k z).mem hf

theorem incoming_down (a : Torus σ H P A) (c : Chart x y P) (hp : 0 < P)
    (h : Kernel x y ε K) {k : ℕ} (hk : k < H) (z : G) :
    down x y (σ k) (outgoing x y P σ K A k) z =
      B (incoming x y P σ K A k z) :=
  down_of_rows (x := x) (y := y) (s := σ k)
    (u := incoming x y P σ K A k) (v := outgoing x y P σ K A k)
    (fun w => sample_mem (f := fun p => A k p true) h c hp σ k (fun p _ => a.ok k p true) w)
    (aligned a c K hk) z

theorem sampled (a : Torus σ H P A) (c : Chart x y P) (hp : 0 < P)
    (h : Kernel x y ε K) : Stack x y σ H (outgoing x y P σ K A) := by
  refine ⟨fun k _ z => sample_mem (f := fun p => A k p false) h c hp σ (k+1) (fun p _ => a.ok k p false) z,?_⟩
  intro k hk p
  rw [incoming_down a c hp h hk,B,B]
  simp only [incoming,outgoing,sample,weighted,a.ver k hk]

theorem sample_grad (h : Kernel x y ε K) (hp : 0 < P)
    (σ : ℕ → Bool) (k : ℕ) (hf : ∀ p ∈ square P, f p ∈ domain) (j : Fin 4) :
    Grad x y ε (fun z => sample x y P σ K k f z j) := by
  intro z v hv
  simp only [sample,weighted,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le (square_ne hp) fun p m => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg ((hf p m).1 j).1,
    show z+v-coord x y σ k p = z-coord x y σ k p+v by abel]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((hf p m).1 j).2).trans (h.lip _ _ hv)

theorem sample_cost (h : Kernel x y ε K) (c : Chart x y P) (hp : 0 < P)
    (σ : ℕ → Bool) (k : ℕ) (hf : ∀ p ∈ square P, f p ∈ domain) :
    (𝔼 z, charge (sample x y P σ K k f z)) ≤ 𝔼 p ∈ square P, charge (f p) := by
  refine (expect_le_expect fun z _ => (h.chart c hp σ k z).convex hf).trans_eq ?_
  rw [expect_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [← expect_mul,h.right,one_mul]

end
end DiamondDimerizationEntropy.Mesh
