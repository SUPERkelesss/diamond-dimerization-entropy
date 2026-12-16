module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridLaw.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBox

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section

variable (σ : Stack) (D : Finset Cell)

def restrictFlow (F : Wire → ℝ) (e : Bond σ D) := F e.val

def Law (t : ℝ) (F : Wire → ℝ) : Prop :=
  ∀ x ∈ D, (∑ i : Fin 4, F (x,i)) = t ∧ (∑ i : Fin 4, F (src σ i x,i)) = t

def budget (t : ℝ) : Vertex D → ℝ
  | none => 0
  | some (_,false) => t
  | some (_,true) => -t

theorem budget_int {t : ℝ} (ht : ∃ z : ℤ, t = z) (v : Vertex D) :
    ∃ z : ℤ, budget D t v = z := by
  obtain ⟨z,rfl⟩ := ht
  rcases v with _ | ⟨x,_ | _⟩
  · exact ⟨0,by simp [budget]⟩
  · exact ⟨z,rfl⟩
  · exact ⟨-z,by simp [budget]⟩

theorem total_budget (t : ℝ) : ∑ v, budget D t v = 0 := by
  simp [Fintype.sum_option,Fintype.sum_prod_type,budget]

theorem div_false (F : Wire → ℝ) (x : ↥D) :
    FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F) (site D x.val false) =
      ∑ i : Fin 4, F (x.val,i) := by
  simp only [FlowHall.div, ite_eq_right (head_ne σ D x _), sub_zero, ← sum_filter]
  apply sum_bij' (fun e _ => e.val.2) (fun i _ => fromCell σ D x i)
  · exact fun _ _ => mem_univ _
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,tail_fromCell σ D x i⟩
  · exact fun e he => ((tail_eq σ D x e).mp (mem_filter.mp he).2).symm
  · exact fun _ _ => rfl
  · intro e he
    exact congrArg (restrictFlow σ D F) ((tail_eq σ D x e).mp (mem_filter.mp he).2)

theorem div_true (F : Wire → ℝ) (x : ↥D) :
    FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F) (site D x.val true) =
      -(∑ i : Fin 4, F (src σ i x.val,i)) := by
  simp only [FlowHall.div, ite_eq_right (tail_ne σ D x _), zero_sub, sum_neg_distrib,
    ← sum_filter, neg_inj]
  apply sum_bij' (fun e _ => e.val.2) (fun i _ => toCell σ D x i)
  · exact fun _ _ => mem_univ _
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,head_toCell σ D x i⟩
  · exact fun e he => ((head_eq σ D x e).mp (mem_filter.mp he).2).symm
  · exact fun _ _ => rfl
  · intro e he
    exact congrArg (restrictFlow σ D F) ((head_eq σ D x e).mp (mem_filter.mp he).2)

theorem law_iff (t : ℝ) (F : Wire → ℝ) :
    Law σ D t F ↔ FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F) = budget D t := by
  constructor
  · intro h
    let d := FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F)
    have eq (p : ↥D × Bool) : d (some p) = budget D t (some p) := by
      rcases p with ⟨x,_ | _⟩
      · simpa only [site,dite_eq_left x.property,budget] using
          (div_false σ D F x).trans (h _ x.property).1
      · simpa only [site,dite_eq_left x.property,budget] using
          (div_true σ D F x).trans (congrArg Neg.neg (h _ x.property).2)
    funext v
    cases v with
    | some p => exact eq p
    | none =>
      have e : ∑ v, d v = ∑ v, budget D t v :=
        (total_div_zero _ _ _).trans (total_budget D t).symm
      simp only [Fintype.sum_option,eq,add_left_inj] at e
      exact e
  · intro h x hx
    have e := div_false σ D F ⟨x,hx⟩
    have g := div_true σ D F ⟨x,hx⟩
    rw [h] at e g
    simp only [site,dite_eq_left hx,budget,neg_inj] at e g
    exact ⟨e.symm,g.symm⟩

theorem Law.div_false {t : ℝ} {F : Wire → ℝ} (h : Law σ D t F) {x : Cell} (hx : x ∈ D) :
    FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F) (site D x false) = t :=
  (GridIce.div_false σ D F ⟨x,hx⟩).trans (h x hx).1

theorem Law.div_true {t : ℝ} {F : Wire → ℝ} (h : Law σ D t F) {x : Cell} (hx : x ∈ D) :
    FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F) (site D x true) = -t :=
  (GridIce.div_true σ D F ⟨x,hx⟩).trans (congrArg Neg.neg (h x hx).2)

theorem Law.div_none {t : ℝ} {F : Wire → ℝ} (h : Law σ D t F) :
    FlowHall.div (tail σ D) (head σ D) (restrictFlow σ D F) none = 0 := by
  rw [(law_iff σ D t F).mp h]
  rfl

end
end DiamondDimerizationEntropy.GridIce
