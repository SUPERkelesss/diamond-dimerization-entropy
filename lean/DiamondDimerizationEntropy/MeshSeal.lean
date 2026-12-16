module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSeal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSlice

/-! The free-top and zero-top problems agree to arbitrarily
small error in macroscopic units at large height. The choices of
height and resolution are uniform over all signs and all tests with
the stated bounds. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {C η : ℝ}

def CanSeal (L H N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N] {σ : ℕ → Bool} {U : Flow (Space L N)} {g : Space L N → ℝ},
    Test L N C g → Free (X L N) (Y L N) 1 σ (H*N) U →
    ∃ W, Sealed (X L N) (Y L N) 1 σ (H*N) W ∧
      U.value σ (H*N) g ≤ W.value σ (H*N) g + N*η

theorem free_to_sealed (L : ℕ) [NeZero L] (hc : 0 ≤ C) (he : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ N in atTop, CanSeal L H N C η := by
  have e : 0 < η/3 := by positivity
  have l : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨u,hu,endcap⟩ := bridge L (div_pos e l)
  obtain ⟨K,k,hK,hk,slice⟩ := regular_slice L hc e (half_pos hu)
  obtain ⟨r,hr,hr',dil⟩ := small_factor (2*C+K*bulkP 0) e
  obtain ⟨P,_,small⟩ := small_mass hc (show 0 < min (r/8) (u/2) by positivity)
  filter_upwards [eventually_ge_atTop (K+L),eventually_ge_atTop P] with H hH hP
  filter_upwards [eventually_ge_atTop k] with N hn
  intro inst σ U g hg a
  rcases le_total (U.value σ (H*N) g) 0 with neg|pos
  · refine ⟨_,blank_sealed _ _ _ _ _,neg.trans ?_⟩
    rw [blank_value,zero_add]
    positivity
  have budget : energy U σ (H*N) ≤ N*C :=
    (sub_nonneg.mp pos).trans ((le_abs_self _).trans (gain_bound hg.1 a.base))
  obtain ⟨t,ht,V,v,ev,top,loss⟩ :=
    slice hn (Nat.mul_le_mul_right N (by omega)) hg a budget
  have mass := small (Nat.mul_le_mul_right N hP) v ev
  have len : t+L*N ≤ H*N :=
    (Nat.add_le_add_right ht _).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right N hH)
  obtain ⟨Z,z,sup,mean,cost⟩ :=
    (v.cut (show t ≤ H*N by omega)).subtract hg.1 hr hr' (le_min_iff.mp mass).1
      (le_min_iff.mp mass).2 top
  obtain ⟨R,aR,bR,cR⟩ := endcap (rest σ t) (Z.b t) sup mean
  obtain ⟨W,w,eq⟩ := (Sealed.join z aR (fun p => (bR p).symm)).pad len g
  refine ⟨W,w,?_⟩
  rw [eq,join_value]
  have a₁ : r*(2*(N*C)+t*bulkP 0) ≤ N*(η/3) := by
    have h : (t:ℝ) ≤ K*(N:ℝ) := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_left dil (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h bulk_nonneg) hr.le]
  have a₂ : energy R (rest σ t) (L*N) ≤ N*(η/3) := by
    exact cR.trans_eq (by rw [Nat.cast_mul]; field_simp)
  linarith only [a₁,a₂,cost,loss]

end
end DiamondDimerizationEntropy.Mesh
