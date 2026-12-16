module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowCircle.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshTranslate
public import DiamondDimerizationEntropy.AxisTiling

/-! Block coordinates on the slow circle. Each block contains N
microscopic sites, one macroscopic unit in the fast scale. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem zavg (N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    (𝔼 i, f i) = 𝔼 k ∈ range N, f k := by
  have e : (𝔼 i : Fin N, f (i.val : ZMod N)) = 𝔼 i, f i := by
    refine Fintype.expect_equiv (ZMod.finEquiv N).toEquiv _ _ ?_
    intro i
    change f _ = f (ZMod.finEquiv N i)
    rw [← AxisTiling.val_finEquiv i,ZMod.natCast_zmod_val]
  rw [← e,expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,card_univ,Fintype.card_fin]
  exact congrArg (· / (N:ℝ)) (Fin.sum_univ_eq_sum_range (fun j => f j) N)

theorem zavg_val (N : ℕ) [NeZero N] (f : ℕ → ℝ) :
    (𝔼 i : ZMod N, f i.val) = 𝔼 k ∈ range N, f k := by
  rw [zavg]
  exact expect_congr rfl fun k hk => congrArg f (ZMod.val_natCast_of_lt (mem_range.mp hk))

theorem zstep (x : ZMod N) (h : x.val+1 < N) : (x+1).val = x.val+1 := by
  rw [← ZMod.val_natCast_of_lt h,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]

def pack (L N : ℕ) [NeZero L] [NeZero N] : ZMod L × ZMod N ≃ ZMod (L*N) where
  toFun z := ↑(z.1.val * N + z.2.val)
  invFun p := (↑(p.val / N),↑(p.val % N))
  left_inv := by
    rintro ⟨i,j⟩
    have h : i.val*N+j.val < L*N :=
      (Nat.add_lt_add_left j.val_lt _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.val_lt)
    simp only [ZMod.val_natCast_of_lt h]
    rw [Nat.mul_comm i.val N,Nat.mul_add_div (NeZero.pos N),Nat.mul_add_mod,
      Nat.div_eq_of_lt j.val_lt,Nat.mod_eq_of_lt j.val_lt,Nat.add_zero,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  right_inv := by
    intro p
    have h : p.val / N < L := (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr p.val_lt
    dsimp only
    rw [ZMod.val_natCast_of_lt h,ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N)),
      Nat.mul_comm (p.val/N) N,Nat.div_add_mod,ZMod.natCast_zmod_val]

def band (N : ℕ) [NeZero N] (y : ZMod (L*N)) : ZMod L := ↑(y.val / N)
def part (N : ℕ) [NeZero N] (p : Space L N) : ZMod L := band N p.2

theorem pack_val (i : ZMod L) (j : ZMod N) : (pack L N (i,j)).val = i.val*N+j.val :=
  ZMod.val_natCast_of_lt ((Nat.add_lt_add_left j.val_lt _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.val_lt))

@[simp] theorem band_pack (i : ZMod L) (j : ZMod N) : band N (pack L N (i,j)) = i :=
  congrArg Prod.fst ((pack L N).symm_apply_apply (i,j))

theorem pack_eq (i : ZMod L) (j : ZMod N) :
    pack L N (i,j) = (i.val:ZMod (L*N)) * N + j.val := by
  change (↑(i.val*N+j.val) : ZMod (L*N)) = _
  rw [Nat.cast_add,Nat.cast_mul]

theorem pack_avg (f : ZMod (L*N) → ℝ) :
    (𝔼 y, f y) = 𝔼 i, 𝔼 j, f (pack L N (i,j)) := by
  have e := Fintype.expect_equiv (pack L N) (fun z => f (pack L N z)) f (fun _ => rfl)
  rw [← e,← univ_product_univ,expect_product]

end
end DiamondDimerizationEntropy.Slow
