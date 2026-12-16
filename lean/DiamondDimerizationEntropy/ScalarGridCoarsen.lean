module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridCoarsen.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridBox

/-! Cell means preserve the integral with the exact area factor. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {K l t i k : ℕ} [NeZero K] [NeZero l] {a b s ε : ℝ} {U V : P → ℝ} {p : P}

def coarse (l : ℕ) (f : ℕ → ℕ → ℝ) (i k : ℕ) :=
  𝔼 u ∈ range l, 𝔼 v ∈ range l, f (i*l+u) (k*l+v)

def pair (l : ℕ) (f : ℕ → ℕ → P) (i k : ℕ) : P :=
  (coarse l (fun x z => (f x z).1) i k,coarse l (fun x z => (f x z).2) i k)

theorem sum_group (n l : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (n*l), f j = ∑ i ∈ range n, ∑ u ∈ range l, f (i*l+u) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem mean_group (n l : ℕ) (f : ℕ → ℝ) :
    (𝔼 j ∈ range (n*l), f j) = 𝔼 i ∈ range n, 𝔼 u ∈ range l, f (i*l+u) := by
  simp only [expect_eq_sum_div_card,card_range,Nat.cast_mul,← sum_div]
  rw [sum_group]
  ring

theorem grouped (K t l : ℕ) (f : ℕ → ℕ → ℝ) :
    total K t (coarse l f) = total (K*l) (t*l) f := by
  have h (k : ℕ) : (𝔼 i ∈ range K, coarse l f i k) =
      (∑ v ∈ range l, 𝔼 i ∈ range (K*l), f i (k*l+v))/l := by
    have e := expect_comm (range K) (range l) (fun i v => 𝔼 u ∈ range l, f (i*l+u) (k*l+v))
    simp_rw [coarse,expect_comm (range l) (range l) (fun u v => f (_*l+u) (k*l+v)),mean_group K l]
    rw [e,expect_eq_sum_div_card,card_range]
  simp only [total,h,← sum_div,Nat.cast_mul]
  rw [sum_group t l]
  ring

theorem coarse_one (f : ℕ → ℕ → ℝ) : coarse 1 f = f := by
  funext i k
  simp [coarse,range_one]

theorem pair_one (f : ℕ → ℕ → P) : pair 1 f = f := by
  funext i k
  simp [pair,coarse_one]

theorem coarse_bound {f : ℕ → ℕ → ℝ} (h : ∀ i k, |f i k| ≤ a) (i k : ℕ) :
    |coarse l f i k| ≤ a :=
  (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr (NeZero.ne l)) fun _ _ =>
    (abs_expect_le _ _).trans (expect_le (nonempty_range_iff.mpr (NeZero.ne l)) fun _ _ => h _ _))

theorem pair_mem (v : Lip a b V) (i k : ℕ) :
    pair l (stencil (K*l) V) i k ∈ AngularDomination.rect a b :=
  ⟨coarse_bound (fun x z => (stencil_mem v x z).1) i k,
   coarse_bound (fun x z => (stencil_mem v x z).2) i k⟩

end
end DiamondDimerizationEntropy.ScalarGrid
