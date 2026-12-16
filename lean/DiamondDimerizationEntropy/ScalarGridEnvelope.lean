module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridEnvelope.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridWalk

/-! An infimum of cones extends all lattice nodes exactly and preserves both directional Lipschitz constants. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

def roof (a b B : ℝ) (t : ℕ) (J : Flow (ZMod N)) (p : P) (w : ℤ × ℕ) :=
  height t J B w.1 w.2 + a*|p.1 - (w.1:ℝ)/N| + b*|p.2 - coord N w.2|

def extension (a b B : ℝ) (t : ℕ) (J : Flow (ZMod N)) (p : P) :=
  ⨅ w, roof a b B t J p w

namespace Valid
variable (v : Valid a b B t J) (ha : 0 ≤ a) (hb : 0 ≤ b)
include v ha hb

theorem from_node (p : P) (x : ℤ) (k : ℕ) (w : ℤ × ℕ) :
    height t J B x k - a*|(x:ℝ)/N-p.1| - b*|coord N k-p.2| ≤ roof a b B t J p w := by
  unfold roof
  linarith only [le_of_abs_le (v.walk hb x w.1 k w.2),
    mul_le_mul_of_nonneg_left (abs_sub_le ((x:ℝ)/N) p.1 ((w.1:ℝ)/N)) ha,
    mul_le_mul_of_nonneg_left (abs_sub_le (coord N k) p.2 (coord N w.2)) hb]

theorem below_roof (p : P) (w : ℤ × ℕ) :
    extension a b B t J p ≤ roof a b B t J p w := by
  refine ciInf_le ?_ w
  exact ⟨_,by rintro _ ⟨z,rfl⟩; exact v.from_node ha hb p 0 0 z⟩

theorem exact_node (x : ℤ) (k : ℕ) :
    extension a b B t J ((x:ℝ)/N,coord N k) = height t J B x k := by
  refine le_antisymm ((v.below_roof ha hb _ (x,k)).trans_eq (by simp [roof])) ?_
  refine le_ciInf fun w => ?_
  simpa using v.from_node ha hb ((x:ℝ)/N,coord N k) x k w

theorem upper (p q : P) :
    extension a b B t J p - a*|p.1-q.1| - b*|p.2-q.2| ≤ extension a b B t J q := by
  refine le_ciInf fun w => ?_
  have e := v.below_roof ha hb p w
  unfold roof at e ⊢
  linarith only [e,mul_le_mul_of_nonneg_left (abs_sub_le p.1 q.1 ((w.1:ℝ)/N)) ha,
    mul_le_mul_of_nonneg_left (abs_sub_le p.2 q.2 (coord N w.2)) hb]

theorem lip : Lip a b (extension a b B t J) := by
  constructor
  · intro x y z
    have e := v.upper ha hb (x,z) (y,z)
    have d := v.upper ha hb (y,z) (x,z)
    simp only [sub_self,abs_zero,mul_zero,sub_zero] at e d
    rw [abs_sub_comm y x] at d
    rw [abs_le]
    constructor <;> linarith
  intro x y z
  have e := v.upper ha hb (x,y) (x,z)
  have d := v.upper ha hb (x,z) (x,y)
  simp only [sub_self,abs_zero,mul_zero,sub_zero] at e d
  rw [abs_sub_comm z y] at d
  rw [abs_le]
  constructor <;> linarith

end Valid

end
end DiamondDimerizationEntropy.ScalarGrid
