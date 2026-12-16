module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridCutoff.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridRamp
public import DiamondDimerizationEntropy.GridPad
public import DiamondDimerizationEntropy.GridBox

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Grid3 Finset
noncomputable section

def taper (l r : Cell) (n : ℕ) (x : Cell) :=
  ramp l.1 r.1 n x.1 * ramp l.2.1 r.2.1 n x.2.1 * ramp l.2.2 r.2.2 n x.2.2

def lift (D : Finset Cell) (f : Cell → ℝ) : Vertex D → ℝ
  | none => 0
  | some (x,_) => f x.val

variable {l r x : Cell} {n : ℕ} {D : Finset Cell}

theorem taper_nonneg (l r : Cell) (n : ℕ) (x : Cell) : 0 ≤ taper l r n x :=
  mul_nonneg (mul_nonneg (ramp_nonneg _ _ _ _) (ramp_nonneg _ _ _ _)) (ramp_nonneg _ _ _ _)

theorem taper_le_one (l r : Cell) (hn : 0 < n) (x : Cell) : taper l r n x ≤ 1 := by
  unfold taper
  refine (mul_le_of_le_one_right (mul_nonneg (ramp_nonneg _ _ _ _) (ramp_nonneg _ _ _ _))
    (ramp_le_one _ _ hn _)).trans ?_
  exact (mul_le_of_le_one_right (ramp_nonneg _ _ _ _) (ramp_le_one _ _ hn _)).trans
    (ramp_le_one _ _ hn _)

theorem taper_one (hn : 0 < n) (hx : x ∈ box l r) : taper l r n x = 1 := by
  simp only [box,mem_product] at hx
  rw [taper,ramp_one hn hx.1,ramp_one hn hx.2.1,ramp_one hn hx.2.2,one_mul,one_mul]

theorem taper_zero (hx : x ∉ pad l r n) : taper l r n x = 0 := by
  simp only [pad,box,down,up,mem_product] at hx
  unfold taper
  by_cases h₁ : x.1 ∈ Icc (l.1-n) (r.1+n)
  · by_cases h₂ : x.2.1 ∈ Icc (l.2.1-n) (r.2.1+n)
    · have h₃ : x.2.2 ∉ Icc (l.2.2-n) (r.2.2+n) := fun h => hx ⟨h₁,h₂,h⟩
      rw [ramp_zero h₃,mul_zero]
    · rw [ramp_zero h₂,mul_zero,zero_mul]
  · rw [ramp_zero h₁,zero_mul,zero_mul]

theorem lift_site (sub : pad l r n ⊆ D) (x : Cell) (i : Bool) :
    lift D (taper l r n) (site D x i) = taper l r n x := by
  by_cases hx : x ∈ D
  · simp [site,hx,lift]
  · simp [site,hx,lift,taper_zero (show x ∉ pad l r n from fun h => hx (sub h))]

theorem lift_one (hn : 0 < n) (v : Vertex D) (hv : v ∈ packet (site D) (box l r))
    (sub : pad l r n ⊆ D) : lift D (taper l r n) v = 1 := by
  obtain ⟨x,hx,i,rfl⟩ := mem_packet.mp hv
  exact (lift_site sub x i).trans (taper_one hn hx)

theorem lift_zero (v : Vertex D) (hv : v ∉ packet (site D) (pad l r n)) :
    lift D (taper l r n) v = 0 := by
  rcases v with _ | ⟨x,i⟩
  · rfl
  · apply taper_zero (x := x.val)
    exact fun hx => hv (mem_packet.mpr ⟨x.val,hx,i,by simp [site,x.property]⟩)

end
end DiamondDimerizationEntropy.GridIce
