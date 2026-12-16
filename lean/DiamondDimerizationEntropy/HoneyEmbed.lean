module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyEmbed.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyLine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
variable {n : ℕ}

def middle (n : ℕ) : Fin n ↪ Fin (n+2) where
  toFun i := i.castSucc.succ
  inj' := by intro i j h; simpa using h

@[simp] theorem middle_val (i : Fin n) : (middle n i).val = i.val+1 := rfl

@[simp] theorem middle_ne_zero (i : Fin n) : middle n i ≠ 0 := by
  exact Fin.succ_ne_zero i.castSucc

@[simp] theorem middle_ne_last (i : Fin n) : middle n i ≠ Fin.last (n+1) := by
  intro h
  have e := congrArg Fin.val h
  simp only [middle_val,Fin.val_last] at e
  omega

def left (S : Mask n) (l : Bool) : Mask (n+2) :=
  if l then insert 0 (S.map (middle n)) else S.map (middle n)

def right (S : Mask n) (r : Bool) : Mask (n+2) :=
  if r then insert (Fin.last (n+1)) (S.map (middle n)) else S.map (middle n)

def embed (w : Move n) : Choices (n+2) := Fin.cons w.1 (Fin.snoc w.2 false)

@[simp] theorem mem_left_middle (S : Mask n) (l : Bool) (i : Fin n) :
    middle n i ∈ left S l ↔ i ∈ S := by cases l <;> simp [left]

@[simp] theorem mem_right_middle (S : Mask n) (r : Bool) (i : Fin n) :
    middle n i ∈ right S r ↔ i ∈ S := by cases r <;> simp [right]

@[simp] theorem mem_left_zero (S : Mask n) (l : Bool) : 0 ∈ left S l ↔ l = true := by
  cases l <;> simp [left,mem_map]

@[simp] theorem mem_right_last (S : Mask n) (r : Bool) :
    Fin.last (n+1) ∈ right S r ↔ r = true := by
  cases r <;> simp [right,mem_map]

@[simp] theorem mem_left_last (S : Mask n) (l : Bool) : Fin.last (n+1) ∉ left S l := by
  cases l <;> simp [left,mem_map]

@[simp] theorem mem_right_zero (S : Mask n) (r : Bool) : 0 ∉ right S r := by
  cases r <;> simp [right,mem_map]

@[simp] theorem embed_zero (w : Move n) : embed w 0 = w.1 := by simp [embed]

@[simp] theorem embed_middle (w : Move n) (i : Fin n) : embed w (middle n i) = w.2 i := by
  change embed w i.castSucc.succ = _
  simp [embed]

@[simp] theorem embed_last (w : Move n) : embed w (Fin.last (n+1)) = false := by
  change embed w (Fin.last n).succ = _
  simp [embed]

theorem left_inj (n : ℕ) (l : Bool) : Function.Injective (fun S : Mask n => left S l) := by
  intro S T h
  change left S l = left T l at h
  ext i
  rw [← mem_left_middle S l i,← mem_left_middle T l i,h]

theorem right_inj (n : ℕ) (r : Bool) : Function.Injective (fun S : Mask n => right S r) := by
  intro S T h
  change right S r = right T r at h
  ext i
  rw [← mem_right_middle S r i,← mem_right_middle T r i,h]

theorem embed_inj (n : ℕ) : Function.Injective (embed (n := n)) := by
  intro w v h
  exact Prod.ext (by simpa using congrFun h 0)
    (funext fun i => by simpa using congrFun h (middle n i))

theorem embed_weight (a b : ℝ) (S : Mask n) (w : Move n) :
    weight a b (left S w.1) (embed w) = (if w.1 then b else 1) * weight a b S w.2 := by
  unfold weight
  rw [Fin.prod_univ_succ,Fin.prod_univ_castSucc]
  simp only [show ∀ i : Fin n, i.castSucc.succ = middle n i from fun _ => rfl,
    show (Fin.last n).succ = Fin.last (n+1) from rfl,mem_left_last,ite_false,mul_one,
    mem_left_middle,mem_left_zero,embed_middle,embed_zero]
  cases w.1 <;> simp

end DiamondDimerizationEntropy.Honey
