module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridQuiet.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridMask
public import DiamondDimerizationEntropy.GridMean
public import DiamondDimerizationEntropy.GridChosen

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section
variable (σ : Stack) (D : Finset Cell)

variable {l r : Cell} {m N k d : ℕ} {q : Wire → ℝ} {c δ B : ℝ}

def osc (σ : Stack) (i : Tag) (q : Wire → ℝ) (x : Cell) : ℝ :=
  if σ x.2.2 = i.1 then q (x,i.2) else 0

def Quiet (T : Finset Cell) (d : ℕ) (B : ℝ) (q : Wire → ℝ) : Prop :=
  ∀ i : Tag, ∑ x ∈ T, |(∑ y ∈ cube 0 d, osc σ i q (x+y)) / ((2*(d:ℝ)+1)^3)| ≤ B

def lossArea (N k d : ℕ) (c : ℝ) : ℝ :=
  (6*d*(3+4*(96*(k:ℝ))) + 96*k + 96)*N^2*c

theorem quiet_flat
    (sub : pad l r m ⊆ D) (width : Width l r m N)
    (hp : 0 < δ) (hc : 0 ≤ c) (wide : c ≤ k*δ)
    (b : ∀ e, |q e| ≤ c) (flat : Quiet σ (pad l r m \ box l r) d B q) :
    Flat σ D l r m δ (96*N^2*c) (B+lossArea N k d c) (restrictFlow σ D q) := by
  intro S hs
  let A := border (tail σ D) (head σ D) S ∩
    between (tail σ D) (block D l r 0) (block D l r m)
  have a : (A.card:ℝ) ≤ 96*k*N^2 := by
    apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ _ := hs
      _ ≤ 96*N^2*(k*δ) := mul_le_mul_of_nonneg_left wide (by positivity)
      _ = _ := by ring
  let R := (3+4*(96*(k:ℝ)))*N^2
  have f (i : Tag) (u w : Cell) :
      |∑ x ∈ chosen D l r m S ∩ box u w, if σ x.2.2 = i.1 then q (x,i.2) else 0| ≤
        B + 6*d*R*c := by
    apply le_trans (mean_bound (osc σ i q) (m := d) (R := R)
      (T := pad l r m \ box l r) (c := c) ?_ ?_ ?_)
    · exact add_le_add_left (flat i) _
    · intro x
      unfold osc
      split
      · exact b _
      simpa
    · intro x hx
      obtain ⟨s,t,_⟩ := mem_filter.mp (mem_inter.mp hx).1
      exact mem_sdiff.mpr ⟨s,t⟩
    · intro v hv
      have r' := chosen_side σ D sub width S u w v hv
      have z : ((side (chosen D l r m S ∩ box u w) v).card:ℝ) ≤
          3*N^2+4*A.card := by exact_mod_cast r'
      unfold R
      linarith only [z,a]
  have g := mask_flat σ D sub hc (q := q) (fun e _ => b e) S f
  have area := perimeter σ D sub (N := N) width
  have area' : ((((border (tail σ D) (head σ D) (block D l r 0)).card:ℝ)+
      (border (tail σ D) (head σ D) (block D l r m)).card)) ≤ 96*N^2 := by
    exact_mod_cast area
  intro i u w
  apply le_trans (g i u w)
  unfold R lossArea
  dsimp [A] at a
  linarith only [mul_le_mul_of_nonneg_right a hc,mul_le_mul_of_nonneg_right area' hc]

end

end DiamondDimerizationEntropy.GridIce
