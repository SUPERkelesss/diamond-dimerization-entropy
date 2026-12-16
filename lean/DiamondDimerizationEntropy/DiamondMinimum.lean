module

/- Adapted from ice-residual-entropy/lean/IceEntropy/DiamondMinimum.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.DiamondBackground

/-! Compares the tilted and untilted minima, at a fixed vertical mean. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DiamondBackground
open Set DimerCost Prism
noncomputable section
variable {b g : ℝ}

theorem m_zero (hb : b ∈ J) : m b 0 = F (1/4+b,0) := by
  change m b 0 = F (point b)
  rw [F_eq (point_mem hb),A_eq (point_mem hb),m,E,zero_mul,sub_zero]

theorem m_le_zero_force (hb : b ∈ J) (g : ℝ) : m b g ≤ m b 0 := by
  have v := (picked (point_mem hb) g).2 _ (picked (point_mem hb) 0).1
  have z : response (point b) (pick (point b) 0) = 0 := by
    simp only [response,point,add_sub_cancel_left]
    exact rho_zero hb
  change m b g ≤ E (point b) g (pick (point b) 0) at v
  rw [E,z,mul_zero,sub_zero] at v
  rw [value b 0,zero_mul,sub_zero]
  exact v

theorem gain (hb : b ∈ J) (g : ℝ) : m b 0 - m b g ≤ g * rho b g := by
  have l := (picked (point_mem hb) 0).2 _ (picked (point_mem hb) g).1
  change m b 0 ≤ E (point b) 0 (pick (point b) g) at l
  rw [E,zero_mul,sub_zero] at l
  rw [value b g]
  change m b 0 ≤ charge (reference b g) at l
  linarith

end
end DiamondDimerizationEntropy.DiamondBackground
