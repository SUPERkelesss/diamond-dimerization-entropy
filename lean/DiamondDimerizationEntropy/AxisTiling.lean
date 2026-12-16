module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AxisTiling.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Block coordinates on a cyclic axis. The second coordinate varies fastest. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AxisTiling
noncomputable section

def tiles (u a : ℕ) : Fin (u*a) ≃ Fin u × Fin a := finProdFinEquiv.symm

def ztiles (u a : ℕ) [NeZero u] [NeZero a] : ZMod (u*a) ≃ Fin u × ZMod a :=
  (ZMod.finEquiv _).symm.toEquiv.trans ((tiles u a).trans
    (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv a).toEquiv))

def last (a : ℕ) [NeZero a] : Fin a := ⟨a-1, by have := NeZero.pos a; omega⟩

def zlast (a : ℕ) [NeZero a] : ZMod a := ZMod.finEquiv a (last a)

variable {u a : ℕ} [NeZero u] [NeZero a]

theorem val_finEquiv (i : Fin a) : (ZMod.finEquiv a i).val = i.val := by
  cases a with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ a => rfl

theorem lt_iff_ne_last (i : Fin a) : i.val + 1 < a ↔ i ≠ last a := by
  rw [Ne, Fin.ext_iff]
  simp only [last]
  omega

theorem pos_iff_ne_zero (i : Fin a) : 0 < i.val ↔ i ≠ 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_zero]
  omega

theorem lt_iff_ne_zlast (p : ZMod a) : p.val + 1 < a ↔ p ≠ zlast a := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv a).surjective p
  simp only [val_finEquiv, lt_iff_ne_last, zlast, ne_eq, EmbeddingLike.apply_eq_iff_eq]

theorem zpos_iff_ne_zero (p : ZMod a) : 0 < p.val ↔ p ≠ 0 := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv a).surjective p
  rw [val_finEquiv, pos_iff_ne_zero, map_ne_zero_iff _ (ZMod.finEquiv a).injective]

private theorem rotate_val (i : Fin a) (h : i.val + 1 < a) :
    (finRotate a i).val = i.val + 1 := by
  cases a with
  | zero => exact Fin.elim0 i
  | succ a =>
    apply coe_finRotate_of_ne_last
    intro he
    subst i
    simp at h

theorem tiles_rotate (i : Fin (u*a)) (h : (tiles u a i).2.val + 1 < a) :
    tiles u a (finRotate (u*a) i) = ((tiles u a i).1, finRotate a (tiles u a i).2) := by
  obtain ⟨⟨k,j⟩, rfl⟩ := (tiles u a).symm.surjective i
  rw [Equiv.apply_symm_apply] at h ⊢
  change j.val + 1 < a at h
  have hl := (finProdFinEquiv (k,finRotate a j)).isLt
  change (finRotate a j).val + a * k.val < u*a at hl
  rw [rotate_val j h] at hl
  apply (tiles u a).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rw [rotate_val _ (by change j.val + a * k.val + 1 < u*a; omega)]
  change j.val + a * k.val + 1 = (finRotate a j).val + a * k.val
  rw [rotate_val j h]
  omega

theorem ztiles_add (p : ZMod (u*a)) (h : (ztiles u a p).2.val + 1 < a) :
    ztiles u a (p+1) = ((ztiles u a p).1, (ztiles u a p).2 + 1) := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv (u*a)).surjective p
  have he (j : Fin (u*a)) : ztiles u a (ZMod.finEquiv _ j) =
      ((tiles u a j).1, ZMod.finEquiv a (tiles u a j).2) := by simp [ztiles, Prod.map]
  rw [he, val_finEquiv] at h
  have hi : ZMod.finEquiv (u*a) i + 1 = ZMod.finEquiv (u*a) (finRotate _ i) := by
    rw [finRotate_apply, map_add, map_one]
  rw [hi, he, he, tiles_rotate i h]
  simp [finRotate_apply]

theorem ztiles_sub (p : ZMod (u*a)) (h : 0 < (ztiles u a p).2.val) :
    ztiles u a (p-1) = ((ztiles u a p).1, (ztiles u a p).2 - 1) := by
  let x := (ztiles u a p).2
  have hx : (x-1).val + 1 < a := by
    have hl := x.val_lt
    change 0 < x.val at h
    have he : x - 1 = ((x.val-1 : ℕ) : ZMod a) := by
      rw [Nat.cast_sub h, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast_of_lt (by omega)]
    omega
  let q := (ztiles u a).symm ((ztiles u a p).1,x-1)
  have hq : ztiles u a q = ((ztiles u a p).1,x-1) := Equiv.apply_symm_apply _ _
  have hp : q + 1 = p := by
    apply (ztiles u a).injective
    rw [ztiles_add q (by rw [hq]; exact hx), hq]
    simp [x]
  rw [← eq_sub_iff_add_eq.mpr hp]
  exact hq

end
end DiamondDimerizationEntropy.AxisTiling
