module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyAssemble.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyLayers
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Grid3 GridIce PairGraph Finset Real
variable {m : ℕ}

abbrev StackSet (m : ℕ) := Side m → {W : Board (2*m+1) // Valid W}
abbrev SolidSet (m : ℕ) := {X : Table diamond (cube 0 m) // Solid (cube 0 m) X.val}

theorem exists_solid (W : StackSet m) :
    ∃ X : SolidSet m, view X.val.val = lay (fun z => (W z).val) := by
  obtain ⟨X,e,off⟩ := realize _ (lay_ok (m := m) (fun z => (W z).val))
  refine ⟨⟨⟨X,?_,off⟩,?_,?_⟩,e⟩
  · rintro ⟨u,t⟩ hu
    obtain ⟨x,y,z,rfl⟩ := at_surj u ((mem_nodes _ _).mp hu)
    change total (view X x y z t) = 1
    rw [e]
    have l := (local_iff _).mp (W z).property x y
    cases t
    · exact l.1
    · exact l.2
  · intro u hu
    obtain ⟨x,y,z,rfl⟩ := at_surj u hu
    change view X x y z false 3 = false
    rw [e]
    rfl
  · intro u hu
    obtain ⟨x,y,z,rfl⟩ := at_surj u hu
    change view X x y z true 3 = false
    rw [e]
    rfl

private theorem stack_weight (h : Tilt) (X : Bits) (W : StackSet m)
    (e : view X = lay (fun z => (W z).val)) :
    exp (energy (cube 0 m) h X) = exp (vol m*h 2) *
      ∏ z, cost (exp (h 0-h 2)) (exp (h 1-h 2)) (W z).val := by
  have eq (x y z : Side m) (i : Fin 4) :
      X (atCell x y z,i) = out (W z).val x y i := by
    change view X x y z false i = _
    rw [e]
    rfl
  rw [energy,cube_sum,exp_sum]
  simp only [flow,eq,costs _ h (W _).property,prod_mul_distrib]
  congr 1
  rw [prod_const,card_univ,← exp_nat_mul]
  simp only [Side,Fintype.card_fin,vol,card_cube,Nat.cast_pow]
  congr 1
  ring

theorem solid_product (h : Tilt) (f : SolidSet m ≃ StackSet m)
    (hf : ∀ X, view X.val.val = lay (fun z => (f X z).val)) :
    solidSum (cube 0 m) h = exp (vol m*h 2) *
      fullSum (2*m+1) (exp (h 0-h 2)) (exp (h 1-h 2)) ^ (2*m+1) := by
  let P := fun X : Table diamond (cube 0 m) => Solid (cube 0 m) X.val
  rw [solidSum,← sum_filter,sum_subtype (univ.filter P) (by simp : ∀ X, X ∈ univ.filter P ↔ P X)]
  simp only [stack_weight h _ _ (hf _),← mul_sum]
  congr 1
  let c := fun W : {W : Board (2*m+1) // Valid W} =>
    cost (exp (h 0-h 2)) (exp (h 1-h 2)) W.val
  rw [Equiv.sum_comp f (fun W => ∏ z, c (W z)),← Fintype.prod_sum (fun _ : Side m => c)]
  simp only [c,board_sum,prod_const,card_univ,Side,Fintype.card_fin]

end DiamondDimerizationEntropy.Honey
