module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowBlocks.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowCircle

/-! Partitions into horizontal strips of width one. Their projection
budget stays bounded even for a completely irregular bottom trace. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem pack_move (i : ZMod L) (j : ZMod N) (h : ℕ) :
    pack L N (i,j) + ↑(h*N) = pack L N (i+h,j) := by
  have e (k : ℕ) : ((k:ZMod L).val : ZMod (L*N))*N = (k:ZMod (L*N))*N := by
    have a := congrArg (fun t : ℕ => (↑(t*N) : ZMod (L*N))) (Nat.mod_add_div k L)
    simp only [add_mul,Nat.cast_add,Nat.mul_right_comm L (k/L) N,
      Nat.cast_mul (L*N),ZMod.natCast_self,zero_mul,add_zero] at a
    rw [ZMod.val_natCast,← Nat.cast_mul,← Nat.cast_mul]
    exact a
  rw [pack_eq,pack_eq,show i+(h:ZMod L) = ↑(i.val+h) by simp,e]
  push_cast
  ring

theorem pack_step (i : ZMod L) (j : ZMod N) (h : j.val+1 < N) :
    pack L N (i,j) + 1 = pack L N (i,j+1) := by
  rw [pack_eq,pack_eq,zstep j h]
  push_cast
  ring

theorem band_move (y : ZMod (L*N)) (h : ℕ) :
    band N (y+(↑(h*N) : ZMod (L*N))) = band N y + (h:ZMod L) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (pack L N).surjective y
  rw [pack_move,band_pack,band_pack]

def hopY (L N h : ℕ) : Space L N := (0,↑(h*N))

theorem preserves (L N h : ℕ) [NeZero L] [NeZero N] :
    Preserves (part (L := L) N) (hopY L N h) := by
  intro p z
  simp only [part,Prod.snd_add,hopY,band_move,add_left_inj]

theorem avg_rect {X Y : ℕ} [NeZero X] [NeZero Y] (f : Rect X Y → ℝ) :
    (𝔼 z, f z) = 𝔼 y, 𝔼 x, f (x,y) := by
  rw [← univ_product_univ,expect_product,expect_comm]

theorem avg_blocks (f : Space L N → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, 𝔼 x, f (x,pack L N (i,j)) := by
  rw [avg_rect,pack_avg]

theorem blocks (L N : ℕ) [NeZero L] [NeZero N] :
    Blocks N (X L N) (Y L N) 2 (part N) := by
  intro b hb
  let a := project (part N) b
  have h (p) : |a p| ≤ 1 := project_bound _ hb p
  refine ⟨fun p => (h p).trans (by norm_num),?_⟩
  intro v hv
  rw [gap,avg_blocks]
  let j₀ := AxisTiling.zlast N
  have e : (𝔼 j : ZMod N, if j = j₀ then (2:ℝ) else 0) = 2/N := by
    simp [expect_eq_sum_div_card,ZMod.card]
  have l (i : ZMod L) (j : ZMod N) (x : ZMod N) :
      |a ((x,pack L N (i,j))+v)-a (x,pack L N (i,j))| ≤ if j = j₀ then 2 else 0 := by
    split
    · exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans_eq (by norm_num))
    next n =>
      have t : part N ((x,pack L N (i,j))+v) = part N (x,pack L N (i,j)) := by
        rcases hv with rfl|rfl
        · simp [part,X,east]
        simp [part,Y,north,pack_step i j ((AxisTiling.lt_iff_ne_zlast j).mpr n)]
      exact abs_nonpos_iff.mpr (sub_eq_zero.mpr (byCell _ b _ _ t))
  rw [← mul_div_cancel₀ 2 (res_pos N).ne',← e]
  exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ =>
    expect_le_expect fun j _ => expect_le univ_nonempty fun x _ => l i j x) (res_pos N).le

end
end DiamondDimerizationEntropy.Slow
