module

public import DiamondDimerizationEntropy.DimerPlane
public import DiamondDimerizationEntropy.PlaneXFlip
import all DiamondDimerizationEntropy.DimerOptimizer

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

open DimerCost (projectSlope)

theorem flip_mem (h : p ∈ triangle) : (p.1,-p.2) ∈ triangle := by
  simp only [triangle,mem_ofPred_eq] at *
  exact ⟨h.1,by linarith,by linarith⟩

theorem F_reverse (h : p ∈ triangle) : F (p.1,-p.2) ≤ F p := by
  have z := DimerCost.A_mem h
  have w : DimerCost.A p ∈ DimerCost.fibre (p.1,-p.2) := by
    simpa only [DimerCost.fibre,DimerCost.cap,abs_neg] using z
  refine (DimerCost.F_min (flip_mem h) w).trans_eq ?_
  have r : DimerCost.row (p.1,-p.2) (DimerCost.A p) =
      DimerCost.row p (DimerCost.A p) ∘ Equiv.swap 1 2 := by
    funext i
    fin_cases i <;> norm_num [DimerCost.row,Equiv.swap_apply_def]; ring
  rw [r,DimerCost.F_eq h,Prism.charge,Prism.charge,PairGraph.swap_entropy _ _ (DimerCost.A_row h)]

theorem flip_project (p : P) :
    projectSlope (p.1,-p.2) = ((projectSlope p).1,-(projectSlope p).2) := by
  let x := max 0 (min p.1 1)
  have h : x ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  change (x,max (x-1) (min (-p.2) (1-x))) = (x,-max (x-1) (min p.2 (1-x)))
  congr 1
  rcases le_total p.2 (x-1) with l|l
  · rw [min_eq_right (by linarith : 1-x ≤ -p.2),max_eq_right (by linarith : x-1 ≤ 1-x),
      min_eq_left (by linarith : p.2 ≤ 1-x),max_eq_left l]
    ring
  rcases le_total p.2 (1-x) with u|u
  · rw [min_eq_left (by linarith : -p.2 ≤ 1-x),max_eq_right (by linarith : x-1 ≤ -p.2),
      min_eq_left u,max_eq_right l]
  rw [min_eq_left (by linarith : -p.2 ≤ 1-x),max_eq_left (by linarith : -p.2 ≤ x-1),
    min_eq_right u,max_eq_right (by linarith : x-1 ≤ 1-x)]
  ring

theorem F_project (p : P) : F (projectSlope p) = F p := by
  simp only [F,DimerCost.A,DimerCost.projectSlope_eq (DimerCost.projectSlope_mem p)]

theorem F_even (p : P) : F (p.1,-p.2) = F p := by
  rw [← F_project (p.1,-p.2), flip_project, ← F_project p]
  have h := DimerCost.projectSlope_mem p
  exact le_antisymm (F_reverse h) (by simpa only [neg_neg,Prod.mk.eta] using F_reverse (flip_mem h))

end
end DiamondDimerizationEntropy.DimerPlane
