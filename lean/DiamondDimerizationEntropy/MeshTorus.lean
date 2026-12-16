module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshTorus.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshShift

/-! Rectangular torus chart. The first period is odd and divides the
second. The integer shear therefore preserves normalized averages
on each of the two types of sites. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
noncomputable section

abbrev Rect (X Y : ℕ) := ZMod X × ZMod Y
def east (X Y : ℕ) : Rect X Y := (1,0)
def north (X Y : ℕ) : Rect X Y := (0,1)
def point (X Y : ℕ) (p : Raw) : Rect X Y := (p.1,p.2)

variable {X Y : ℕ}

theorem rect_proj (X Y : ℕ) (p : Raw) :
    proj (east X Y) (north X Y) p = (↑(p.1-p.2),↑(p.1+p.2)) := by
  ext <;> simp [proj,east,north,zsmul_eq_mul]

theorem point_add (X Y : ℕ) (p q : Raw) :
    point X Y (p+q) = point X Y p + point X Y q := by
  ext <;> simp [point]

theorem point_inj {r : ℕ} (hx : r ≤ X) (hy : r ≤ Y) :
    Set.InjOn (point X Y) (square r) := by
  have aux {a b : ℤ} {W : ℕ} (hw : r ≤ W) (ha : 0 ≤ a ∧ a < r) (hb : 0 ≤ b ∧ b < r)
      (e : (a : ZMod W) = b) : a = b := by
    have ar : (a : ZMod W) = a.toNat := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg ha.1]
    have br : (b : ZMod W) = b.toNat := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hb.1]
    have t := congrArg ZMod.val (ar.symm.trans (e.trans br))
    rw [ZMod.val_natCast_of_lt (by omega : a.toNat < W),
      ZMod.val_natCast_of_lt (by omega : b.toNat < W)] at t
    omega
  intro p hp q hq e
  have a := mem_square.mp hp
  have b := mem_square.mp hq
  exact Prod.ext (aux hx a.1 b.1 (congrArg Prod.fst e)) (aux hy a.2 b.2 (congrArg Prod.snd e))

theorem rect_card (X Y : ℕ) [NeZero X] [NeZero Y] : Fintype.card (Rect X Y) = X*Y := by
  rw [Fintype.card_prod,ZMod.card,ZMod.card]

theorem rect_chart [NeZero X] [NeZero Y] (hx : Odd X) (hy : X ∣ Y) :
    Chart (east X Y) (north X Y) Y := by
  constructor
  · intro v p
    have t := (ZMod.natCast_eq_zero_iff Y X).mpr hy
    ext <;> simp [rect_proj,move,t]
  rintro ⟨a,b⟩
  obtain ⟨k,hk⟩ := hx
  have e : (2 : ZMod X)*(k+1) = 1 := by
    have t : (↑(2*(k+1)) : ZMod X) = 1 := by
      rw [show 2*(k+1) = X+1 by omega,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
    simpa using t
  let u := ((k:ZMod X)+1) * (a + b.val)
  have h : 2*u = a + b.val := by rw [show u = _ from rfl,← mul_assoc,e,one_mul]
  refine ⟨(u.val,(b.val:ℤ)-u.val),?_⟩
  rw [rect_proj]
  apply Prod.ext
  · simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    linear_combination h
  simp [add_sub_cancel]

end
end DiamondDimerizationEntropy.Mesh
