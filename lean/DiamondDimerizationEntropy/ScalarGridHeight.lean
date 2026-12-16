module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridHeight.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridSample
public import DiamondDimerizationEntropy.ScalarGridEnvelope

/-! The finite divergence equation and the height formulation agree exactly on every row, including the two ends of the slab. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

theorem roof_shift (a b B : ℝ) (t : ℕ) (J : Flow (ZMod N)) (x z : ℝ) (i : ℤ) (k : ℕ) :
    roof a b B t J (x+1,z) (i+N,k) = roof a b B t J (x,z) (i,k) + B := by
  simp only [roof,height_period,Int.cast_add,Int.cast_natCast,add_div,
    div_self (res_pos N).ne',add_sub_add_right_eq_sub]
  ring

namespace Valid
variable (v : Valid a b B t J) (ha : 0 ≤ a) (hb : 0 ≤ b)
include v ha hb

theorem period : Period 1 B (extension a b B t J) := by
  intro x z
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    apply le_ciInf
    rintro ⟨i,k⟩
    rw [sub_le_iff_le_add,← roof_shift]
    exact v.below_roof ha hb _ _
  apply le_ciInf
  rintro ⟨i,k⟩
  have e := roof_shift a b B t J x z (i-N) k
  rw [sub_add_cancel] at e
  rw [e]
  exact add_le_add_left (v.below_roof ha hb _ _) _

theorem at_node (i k : ℕ) :
    node N (extension a b B t J) i k = height t J B i k := by
  simpa only [node,coord,Int.cast_natCast] using v.exact_node ha hb i k

theorem presents : Presents N t (extension a b B t J) J := by
  constructor
  · intro k h
    funext x
    simp only [sample,ScalarGrid.dx,v.at_node ha hb,Nat.cast_add,Nat.cast_one,
      v.dx _ h,mul_div_cancel₀ _ (res_pos N).ne',Int.cast_natCast,ZMod.natCast_zmod_val]
  intro k h
  funext x
  simp only [sample,dz,v.at_node ha hb,height_up _ _ _ _ h,
    mul_div_cancel₀ _ (res_pos N).ne',Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,ZMod.natCast_zmod_val]

theorem represent :
    ∃ U : P → ℝ, Lip a b U ∧ Period 1 B U ∧ U 0 = 0 ∧ Presents N t U J := by
  refine ⟨_,v.lip ha hb,v.period ha hb,?_,v.presents ha hb⟩
  have e := v.at_node ha hb 0 0
  change extension a b B t J (0,0) = 0
  simpa [node,coord_zero,height_zero] using e

end Valid

end
end DiamondDimerizationEntropy.ScalarGrid
