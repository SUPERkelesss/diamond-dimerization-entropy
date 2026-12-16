module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalBackground.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalExtract
public import DiamondDimerizationEntropy.DiamondMinimum

/-! The exact background for every sign. The shear contributes a linear term in the conserved vertical flux. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

open DiamondBackground (m rho)

variable {s : Bool} {B g j q : ℝ}

theorem in_J (hb : |B| ≤ 1/4) : B ∈ DiamondBackground.J :=
  DiamondBackground.in_range hb

def floorCost (s : Bool) (B g : ℝ) := m B (orient s g) - orient s g*B/3
def resting (s : Bool) (B g : ℝ) := orient s (DiamondBackground.select B (orient s g))

theorem floor_le (a : marks s B j q ∈ domain) (g : ℝ) :
    floorCost s B g ≤ cost s B j q - g*q := by
  have l := DiamondBackground.lower (b := B) a rfl (orient s g)
  change _ ≤ cost s B j q - _ at l
  have d : (marks s B j q 1 + marks s B j q 2 - 2*marks s B j q 0)/3 =
      orient s q - B/3 := by simp [marks]; ring
  rw [d] at l
  unfold floorCost
  cases s <;> simp only [orient_true,orient_false] at l ⊢ <;> linarith only [l]

theorem resting_row (s : Bool) (B g : ℝ) :
    marks s B 0 (resting s B g) = DiamondBackground.reference B (orient s g) := by
  rw [DiamondBackground.ref_formula]
  simp only [marks,resting,orient_twice,show orient s (0:ℝ) = 0 by
    cases s <;> simp,add_zero,sub_zero]

theorem resting_cost (s : Bool) (B g : ℝ) :
    cost s B 0 (resting s B g) - g*resting s B g = floorCost s B g := by
  rw [cost,resting_row,floorCost,DiamondBackground.value,DiamondBackground.rho,resting]
  cases s <;> simp only [orient_true,orient_false] <;> ring

theorem resting_mem (hb : |B| ≤ 1/4) (s : Bool) (g : ℝ) :
    marks s B 0 (resting s B g) ∈ domain := by
  rw [resting_row]
  exact DiamondBackground.reference_mem (in_J hb) _

def flat (N : ℕ) (σ : ℕ → Bool) (B g : ℝ) : Flow (ZMod N) where
  b _ _ := B
  j := 0
  q k _ := resting (σ k) B g

theorem resting_margin {r : ℝ} (hb : |B| ≤ 1/4-r) (_ha : 0 ≤ r) (hr : r ≤ 1/10)
    (h : |rho B (orient s g)| < 1/20) (i : Fin 4) :
    |marks s B 0 (resting s B g) i - 1/2| ≤ 1/2-r := by
  have e := abs_le.mp hb
  have d := abs_lt.mp h
  unfold DiamondBackground.rho at d
  fin_cases i <;> simp only [marks,resting,orient_twice,show orient s (0:ℝ) = 0 by
    cases s <;> simp] <;> simp <;> rw [abs_le] <;> constructor <;> linarith

theorem flat_trial {r : ℝ} (hb : |B| ≤ 1/4-r) (ha : 0 ≤ r) (hr : r ≤ 1/10)
    (h : ∀ s, |rho B (orient s g)| < 1/20) (N : ℕ) (σ : ℕ → Bool) (t : ℕ) :
    Trial σ t B r (flat N σ B g) := by
  refine ⟨⟨?_,fun k _ _ => resting_mem (hb.trans (sub_le_self _ ha)) _ _,
    fun _ => hb.trans (by linarith only [ha])⟩,fun _ => rfl,
    ⟨fun _ => hb.trans (by linarith),fun k _ _ => resting_margin hb ha hr (h (σ k))⟩⟩
  intro k _ x
  simp [flat,diff]

end
end DiamondDimerizationEntropy.Localize
