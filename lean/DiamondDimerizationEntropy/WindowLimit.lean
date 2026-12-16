module

public import DiamondDimerizationEntropy.SlabCode
public import DiamondDimerizationEntropy.WindowGain
public import DiamondDimerizationEntropy.BulkRigidity

/-! Normalization of the finite test on actual cubic tori. The period
of each horizontal axis is a multiple of the fixed window side.
The height of a slab stays fixed throughout this limit. -/
@[expose] public section
namespace DiamondDimerizationEntropy.OpenSheets
open TorusGeometry TorusCount TorusRates PhysicalBoxes BoxRates ThermodynamicLimit
open Real Finset Layers Filter Topology FiniteLaw OpenRouting
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev axis (W n : ℕ) := (n+1)*W
abbrev countTiles (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev dirs (W n : ℕ) := TorusGeometry.positive (axis W n) (axis W n)
abbrev budget (W n m : ℕ) [NeZero W] := ((m:ℝ)+1) * TorusRates.upper (dirs W n) n

theorem stack_rate (a h : ℕ) [NeZero a] [NeZero h] :
    log (ClosedIce.network (route (finRotate h) (fun _ => TorusGeometry.positive a a))).count =
      2 * (a:ℝ)^2 * h * rate ic a a h := by
  cases h with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    rw [ic_rate,cubicRate,volume]
    simp only [Q,Fintype.card_prod,ZMod.card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    change log (ClosedIce.network (cubic (TorusGeometry.positive a a) k)).count = _
    have hn : (a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
    field_simp

variable {W n m : ℕ} [NeZero W]

theorem cycle_count (W n m : ℕ) [NeZero W] :
    log (Fintype.card (Full (stack (dirs W n) n m))) =
    2 * (axis W n : ℝ)^2 * height n m * rate ic (axis W n) (axis W n) (height n m) := by
  rw [card_full]
  exact stack_rate _ _

theorem mask_count (W n : ℕ) [NeZero W] :
    log (Fintype.card (Mask (Q (axis W n) (axis W n)))) =
    (axis W n : ℝ)^2 * log 2 := by
  rw [show Fintype.card (Mask (Q (axis W n) (axis W n))) = 2 ^ (axis W n * axis W n) by
        simp [Mask,Q,ZMod.card], Nat.cast_pow,log_pow]
  push_cast; ring

theorem budget_eq (W n m : ℕ) [NeZero W] :
    budget W n m = ((m:ℝ)+1) * (2*(axis W n : ℝ)^2 * rate ih (axis W n) (axis W n) (n+1)) := by
  rw [budget,TorusRates.upper,ih_rate]
  simp only [dirs,Q,Fintype.card_prod,ZMod.card,Nat.cast_mul,sq]

theorem power_bound (W n m : ℕ) [NeZero W] :
    ‖counts (enter (dirs W n) m) (exit (dirs W n) m)‖ ≤ exp (budget W n m) := by
  rw [homogeneous,budget,← Nat.cast_one (R := ℝ),← Nat.cast_add,exp_nat_mul]
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le _ _) _)

def overhead (W m n : ℕ) :=
  4*((m:ℝ)+1)*W^2*(rate ih (axis W n) (axis W n) (n+1) -
    rate ic (axis W n) (axis W n) (height n m)) + (2*W^2*log 2)*(1/((n:ℝ)+1))

theorem negligible (he : sIh ≤ sIc) (W m : ℕ) [NeZero W] {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ n in atTop, overhead W m n < δ := by
  have s : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have x : Tendsto (axis W) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right (n+1) (NeZero.pos W)) s
  have y : Tendsto (fun n => height n m) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right (n+1) (Nat.succ_pos _)) s
  have h := (valid ih).2 _ _ _ x x s
  have c := (valid ic).2 _ _ _ x x y
  have l := ((h.sub c).const_mul (4*((m:ℝ)+1)*W^2)).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*W^2*log 2))
  exact l.eventually_lt_const (by
    rw [show entropy ih = entropy ic from le_antisymm he BulkRigidity.weak,
      sub_self,mul_zero,mul_zero,add_zero]; exact hp)

theorem budget_gap {δ : ℝ} (h : overhead W m n < δ) :
    2*log (Fintype.card (Full (stack (dirs W n) n m))) +
      ((n:ℝ)+1)*Fintype.card (countTiles n)*δ >
    2*log (Fintype.card (Mask (Q (axis W n) (axis W n)))) + 2*((n:ℝ)+1)*budget W n m := by
  rw [cycle_count,mask_count,budget_eq]
  simp only [countTiles,Fintype.card_prod,Fintype.card_fin,axis,height,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,overhead] at h ⊢
  have e := mul_lt_mul_of_pos_left h (by positivity : 0 < ((n:ℝ)+1)^3)
  field_simp at e
  linarith only [mul_lt_mul_of_pos_left e (by positivity : 0 < ((n:ℝ)+1)^2)]

theorem selected (he : sIh ≤ sIc) (W m : ℕ) [NeZero W]
    {L Y E : Type} [Fintype L] [Fintype Y] [DecidableEq E] [DecidableEq Y]
    [Fintype E] [Nonempty E] (P : Window L Y E) (f : Y → ℝ) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∀ R : Tiling (enter (dirs W n) m) (exit (dirs W n) m) P (countTiles n),
      ∃ i e, Selected P (code (dirs W n) n m).law (R.read i) f ε e := by
  obtain ⟨δ,hδ,k⟩ := window_gain P f hp
  filter_upwards [negligible he W m hδ] with n hn
  intro R
  exact k (code _ _ _) R (power_bound W n m) (budget_gap hn)

end
end DiamondDimerizationEntropy.OpenSheets
