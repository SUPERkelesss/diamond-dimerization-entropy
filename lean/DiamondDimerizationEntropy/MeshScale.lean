module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshScale.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshClose

/-! Restoring the domain after replacing staggered currents by a
single triple. The residual is feasible and therefore has nonnegative
entropy, including at a saturated reference point. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt bulkP entropy)
open scoped BigOperators
noncomputable section

variable {r : ℝ} {a : Tilt}

theorem central {s : Bool} {b j q : ℝ} {δ : ℝ}
    (h : ∀ i, |marks s b j q i-1/2| ≤ 1/2-δ) (hd : 0 ≤ δ) : marks s b j q ∈ domain := by
  refine ⟨fun i => ?_,marks_sum _ _ _ _⟩
  have := abs_le.mp (h i)
  constructor <;> linarith

theorem centered {a : Tilt} (ha : a ∈ domain) (i : Fin 4) : |a i-1/2| ≤ 1/2 := by
  have := ha.1 i
  rw [abs_le]; constructor <;> linarith

theorem recover_marks {s : Bool} {b j q : ℝ} (ha : a ∈ domain) (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ i, |marks s b j q i - a i| ≤ r/4) :
    marks s ((1-r)*b) ((1-r)*j) ((1-r)*q) ∈ domain ∧
      cost s ((1-r)*b) ((1-r)*j) ((1-r)*q) ≤ charge a + r*bulkP 0 := by
  let v := marks s b j q
  let w : Tilt := fun i => 1/4 + ((1-r)/r)*(v i-a i)
  have hw : w ∈ domain := by
    constructor
    · intro i
      have m : |w i - 1/4| ≤ 1/4 := by
        rw [show w i = _ from rfl,add_sub_cancel_left,abs_mul,
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr') hr.le)]
        refine (mul_le_mul_of_nonneg_left (h i)
          (div_nonneg (sub_nonneg.mpr hr') hr.le)).trans ?_
        field_simp; linarith
      rw [abs_le] at m
      constructor <;> linarith
    simp only [w,sum_add_distrib,← mul_sum,sum_sub_distrib,v,marks_sum,ha.2,
      sub_self,mul_zero,add_zero]
    norm_num
  have e : marks s ((1-r)*b) ((1-r)*j) ((1-r)*q) = PairGraph.mix (1-r) r a w := by
    funext i
    rw [marks_scale,PairGraph.mix]
    dsimp only [w,v]
    field_simp; ring
  have u := PairGraph.entropy_mix ha hw (sub_nonneg.mpr hr') hr.le (by ring)
  refine ⟨by rw [e]; exact PairGraph.mix_mem ha hw (sub_nonneg.mpr hr') hr.le (by ring),?_⟩
  rw [cost,charge,e,charge]
  linarith only [u,mul_le_mul_of_nonneg_left (PairGraph.entropy_max ha) hr.le,
    mul_nonneg hr.le (PairGraph.entropy_nonneg hw)]

variable {G : Type} [AddCommGroup G]
namespace Flow

def scale (r : ℝ) (U : Flow G) : Flow G where
  b k z := r*U.b k z
  j k z := r*U.j k z
  q k z := r*U.q k z

variable {x y : G} {U : Flow G} {c ε : ℝ} {σ : ℕ → Bool} {T : ℕ}

theorem Div.scale (u : U.Div x y c T) (r : ℝ) : (U.scale r).Div x y c T := by
  intro k hk p
  simp only [Flow.scale,u k hk p,diff]
  ring

theorem Smooth.scale (u : U.Smooth x y T ε) (hr : |r| ≤ 1) :
    (U.scale r).Smooth x y T ε := by
  have e {a b : ℝ} (h : |a-b| ≤ ε) : |r*a-r*b| ≤ ε := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans h
  intro k hk p v hv
  obtain ⟨a,b,q⟩ := u k hk p v hv
  exact ⟨e a,e b,e q⟩

omit [AddCommGroup G] in
theorem Admits.scale (a : U.Admits σ T) (hr' : r ≤ 1) (hr : 0 ≤ r) :
    (U.scale (1-r)).Margin σ T (r/4) := by
  intro k hk p i
  rw [Flow.scale,row,marks_scale,abs_le]
  have e := (a k hk p).1 i
  unfold row at e
  constructor <;> nlinarith [e.1,e.2]

omit [AddCommGroup G] in
theorem Margin.admits (a : U.Margin σ T r) (hr : 0 ≤ r) : U.Admits σ T :=
  fun k hk p => central (a k hk p) hr

omit [AddCommGroup G] in
theorem Admits.bounds (a : U.Admits σ T) {k} (hk : k < T) (p : G) :
    |U.b (k+1) p| ≤ 1 ∧ |U.j k p| ≤ 1 ∧ |U.q k p| ≤ 1 :=
  marks_bounds (a k hk p)

end Flow
end
end DiamondDimerizationEntropy.Mesh
