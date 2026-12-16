module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyLayers.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneySockets
public import DiamondDimerizationEntropy.HoneyLocal
public import DiamondDimerizationEntropy.HoneyFrozen
import Mathlib.Tactic.FinCases

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Grid3 GridIce PairGraph Finset
noncomputable section
variable {m : ℕ}

abbrev Levels (m : ℕ) := Side m → Board (2*m+1)

def lay (W : Levels m) : View m := fun x y z t =>
  if t then inp (W z) x y else out (W z) x y

theorem down {n : ℕ} [NeZero n] {y : Fin n} (e : y ≠ 0) :
    (y - 1).succ = y.castSucc := by
  apply Fin.ext
  simp [Fin.val_sub_one_of_ne_zero e]
  have : y.val ≠ 0 := fun h => e (Fin.ext h)
  omega

theorem lay_ok (W : Levels m) : Consistent (lay W) := by
  intro x y z u v w i e
  fin_cases i
  · have d := at_inj (a₁ := (x,y,z)) (a₂ := (u,v,w)) (by simpa using e)
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj d |>.imp_right Prod.mk.inj
    rfl
  · change src diamond 1 _ = _ at e
    rw [src_eq₁] at e
    split at e
    next h =>
      have := congrArg Prod.fst e
      simp [atCell] at this
      omega
    next h =>
      have d := at_inj (a₁ := (x-1,y,z)) (a₂ := (u,v,w)) e
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj d |>.imp_right Prod.mk.inj
      change before ((W z).2 y) x = _
      rw [before,ite_eq_right h]
      rfl
  · change src diamond 2 _ = _ at e
    rw [src_eq₂] at e
    split at e
    next h =>
      have := congrArg (fun c : Cell => c.2.1) e
      simp [atCell] at this
      omega
    next h =>
      have d := at_inj (a₁ := (x,y-1,z)) (a₂ := (u,v,w)) e
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj d |>.imp_right Prod.mk.inj
      change (!pick _ _) = (!pick ((W z).1 (y-1).succ) x)
      rw [down h]
  · rfl

def mask {n : ℕ} (f : Fin n → Bool) := univ.filter (fun i => f i = true)

@[simp] theorem pick_mask {n : ℕ} (f : Fin n → Bool) (x : Fin n) : pick (mask f) x = f x := by
  simp [pick,mask]

theorem mask_pick {n : ℕ} (S : Mask n) : mask (pick S) = S := by
  ext i
  simp [mask,pick]

def unpack (v : View m) : Levels m := fun z =>
  (Fin.cons (mask (fun x => !v x 0 z true 2))
      (fun y => mask (fun x => !v x y z false 2)),
   fun y => (v 0 y z true 1,fun x => v x y z false 1))

theorem unpack_lay (W : Levels m) : unpack (lay W) = W := by
  funext z
  apply Prod.ext
  · funext y
    cases y using Fin.cases with
    | zero =>
      simp [unpack,lay,inp,mask_pick]
    | succ y =>
      simp [unpack,lay,out,mask_pick]
  · funext y
    apply Prod.ext
    · change before ((W z).2 y) 0 = _
      simp [before]
    · rfl

end

end DiamondDimerizationEntropy.Honey
