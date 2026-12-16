module

public import DiamondDimerizationEntropy.QuietWall
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow (Foot W Wall large Good compatible trim wall loss expense P)
open Prism
variable {R : ℕ}

open Filter Topology
variable {n k : ℕ}

theorem length_pos (m : ℕ) : 0 < (W m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)

theorem volume_eq (m : ℕ) : vol m = (W m:ℝ)^3 := by
  simp [vol,card_cube,W]

theorem expense_pos (m : ℕ) : 0 < CubicWindow.expense m := by
  have h := CayleyCut.cost_pos (12*W m^2)
  unfold CubicWindow.expense
  positivity

theorem loss_pos (m : ℕ) : 0 < loss m :=
  mul_pos (by positivity) (Nat.cast_pos.mpr (CayleyCut.cost_pos _))

theorem cost_log {r : ℕ} (h : 0 < r) :
    log (CayleyCut.cost r) ≤ r * (log 4 + log r) := by
  have p : 0 < (r:ℝ) := Nat.cast_pos.mpr h
  have b : (CayleyCut.cost r:ℝ) ≤ 4^r * (r:ℝ)^r := by
    exact_mod_cast Nat.mul_le_mul_left (4^r) (Nat.factorial_le_pow r)
  refine (log_le_log (Nat.cast_pos.mpr (CayleyCut.cost_pos _)) b).trans_eq ?_
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,mul_add]

def bound (x : ℝ) := 12 * log 2 + 54 * (log 4 + log 54 + 2 * log x)

theorem expense_cap (m : ℕ) :
    max (log (loss m)) (log (CubicWindow.expense m)) ≤ (W m:ℝ)^2 * bound (W m) := by
  have p := length_pos m
  have a : 1 ≤ (W m:ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
  have b : 0 ≤ log 2 := log_nonneg (by norm_num)
  have z := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ a (n:=2))) b
  have t := cost_log (show 0 < 54 * W m^2 by unfold W; positivity)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at t
  norm_num only [Nat.cast_ofNat] at t
  have hm := log_le_log (Nat.cast_pos.mpr (CayleyCut.cost_pos _))
    (Nat.cast_le.mpr (CayleyCut.cost_mono (show 12*W m^2 ≤ 54*W m^2 by omega)))
  have c : log (Fintype.card (Wall m)) = 5*(W m:ℝ)^2*log 2 := by
    rw [CubicWindow.wall_card,Nat.cast_pow,log_pow]; push_cast; rfl
  have f : log (Fintype.card (CubicWindow.Face m)) = (W m:ℝ)^2*log 2 := by
    rw [CubicWindow.face_card,Nat.cast_pow,log_pow]; push_cast; rfl
  unfold bound
  apply max_le
  · rw [loss,CubicWindow.wide,show 6*(3*W m)^2 = 54*W m^2 by ring,
      log_mul (by positivity) (Nat.cast_pos.mpr (CayleyCut.cost_pos _)).ne',c]
    linarith only [t,z,b]
  rw [CubicWindow.expense,log_mul (by positivity) (Nat.cast_pos.mpr (CayleyCut.cost_pos _)).ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,c,f]
  norm_num only [Nat.cast_ofNat]; linarith only [hm,t,z]

theorem cap_small {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ m in atTop, log (loss m) ≤ vol (large m) * ε ∧ log (CubicWindow.expense m) ≤ vol m * ε := by
  have l : Tendsto (fun x : ℝ => bound x / x) atTop (𝓝 0) := by
    have t : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have a := (tendsto_const_nhds (x:=12*log 2 + 54*(log 4 + log 54))).div_atTop tendsto_id
    simpa only [zero_add,mul_zero] using (a.add (t.const_mul 108)).congr
      (fun x => by dsimp [bound]; ring)
  have g : Tendsto (fun m : ℕ => (W m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun m => show m ≤ W m by unfold W; omega) tendsto_id)
  filter_upwards [(l.comp g).eventually_lt_const h] with m hm
  have a := (div_lt_iff₀ (length_pos m)).mp hm
  have c := (expense_cap m).trans ((mul_le_mul_of_nonneg_left a.le (sq_nonneg _)).trans_eq
    (show (W m:ℝ)^2 * (ε * W m) = vol m * ε by rw [volume_eq]; ring))
  refine ⟨(le_max_left _ _).trans (c.trans ?_),(le_max_right _ _).trans c⟩
  rw [volume_eq,volume_eq,CubicWindow.wide,Nat.cast_mul]
  gcongr
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)

end
end DiamondDimerizationEntropy.Blocks
