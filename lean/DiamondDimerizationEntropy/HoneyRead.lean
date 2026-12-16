module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyRead.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyLayers
import Mathlib.Tactic.FinCases

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Grid3 GridIce PairGraph Finset
noncomputable section
variable {m : ℕ}

theorem view_ok (X : Bits) : Consistent (view (m:=m) X) := by
  intro x y z u w j i e
  simp only [view,socket,e,ite_true,Bool.false_eq_true,ite_false]

private theorem stay (a b c d : Bool)
    (h : a.toNat + (b.toNat + (c.toNat + (d.toNat + 0))) = 1) (g : d = false) :
    (!c && !b) = a := by
  subst d
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem lay_unpack (X : Table diamond (cube 0 m)) (s : Solid (cube 0 m) X.val) :
    lay (unpack (view (m:=m) X.val)) = view X.val := by
  let v := view (m:=m) X.val
  have h (x y z : Side m) : (v x y z false 0).toNat + ((v x y z false 1).toNat +
      ((v x y z false 2).toNat + ((v x y z false 3).toNat + 0))) = 1 := by
    have t := X.property.1 (atCell x y z,false) ((mem_nodes _ _).mpr (at_mem _ _ _))
    simpa only [total,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty] using! t
  have eq (x y z) : out (unpack v z) x y = v x y z false := by
    funext i
    fin_cases i
    · have p := stay _ _ _ _ (h x y z) (s.1 _ (at_mem x y z))
      simpa [unpack,out] using p
    · rfl
    · simp [out,unpack]
    · exact (s.1 _ (at_mem x y z)).symm
  funext x y z t
  cases t
  · exact eq x y z
  change inp (unpack v z) x y = v x y z true
  funext i
  fin_cases i
  · change out (unpack v z) x y 0 = v x y z true 0
    rw [eq]
    exact (view_ok X.val x y z x y z 0 (src_zero _ _)).symm
  · change before _ x = v x y z true 1
    rw [before]
    split
    · subst x; rfl
    next a =>
      exact (view_ok X.val x y z (x-1) y z 1 (by rw [src_eq₁,ite_eq_right a])).symm
  · change (!pick ((unpack v z).1 y.castSucc) x) = v x y z true 2
    by_cases a : y = 0
    · subst y
      simp [unpack]
    rw [← down a]
    simp only [unpack,Fin.cons_succ,pick_mask,Bool.not_not]
    exact (view_ok X.val x y z x (y-1) z 2 (by rw [src_eq₂,ite_eq_right a])).symm
  · exact (s.2 _ (at_mem x y z)).symm

theorem unpack_valid (X : Table diamond (cube 0 m)) (s : Solid (cube 0 m) X.val)
    (z : Side m) : Valid (unpack (view X.val) z) := by
  apply (local_iff _).mpr
  intro x y
  have e := congrFun (congrFun (congrFun (lay_unpack X s) x) y) z
  change total (lay _ x y z false) = 1 ∧ total (lay _ x y z true) = 1
  rw [e]
  exact ⟨X.property.1 (atCell x y z,false) ((mem_nodes _ _).mpr (at_mem _ _ _)),
    X.property.1 (atCell x y z,true) ((mem_nodes _ _).mpr (at_mem _ _ _))⟩

end

end DiamondDimerizationEntropy.Honey
