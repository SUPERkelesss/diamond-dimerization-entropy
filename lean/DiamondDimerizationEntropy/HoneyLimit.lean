module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyLimit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyRiemann
public import DiamondDimerizationEntropy.HoneyBoard

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Filter Topology

theorem full_limit (a b : ℝ)
    (lo : ∀ n [NeZero n], 2 ≤ n → spectrum n a b ^ n ≤ fullSum n a b)
    (hi : ∀ n [NeZero n], fullSum n a b ≤ (2:ℝ)^n * (4*(1+1/b)*spectrum (n+2) a b)^n)
    (hb : 0 < b) :
    Tendsto (fun m : ℕ => Real.log (fullSum (2*m+1) a b) / ((2*m+1:ℕ):ℝ)^2)
      atTop (𝓝 (mean a b)) := by
  let N (m : ℕ) := 2*m+1
  have inst (m : ℕ) : NeZero (N m) := ⟨by unfold N; omega⟩
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by unfold N id; omega) tendsto_id
  have hn' : Tendsto (fun m => N m+2) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_right (N m) 2) hn
  have van : Tendsto (fun m => 1/(N m:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hn
  let C := 4*(1+1/b)
  have hc : 0 < C := by unfold C; positivity
  have ub := (van.const_mul (Real.log 2 + Real.log C)).add
    ((spectrum_limit a b _ hn').mul ((van.const_mul 2).const_add 1))
  rw [mul_zero,mul_zero,add_zero,mul_one,zero_add] at ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (spectrum_limit a b N hn) ub ?_ ?_
  · filter_upwards [hn.eventually (eventually_ge_atTop 2)] with m hm
    have pos : 0 < spectrum (N m) a b := lt_of_lt_of_le zero_lt_one (spectrum_one _ _ _)
    have np : 0 < (N m:ℝ) := by positivity
    have e := Real.log_le_log (pow_pos pos _) (lo (N m) hm)
    rw [Real.log_pow] at e
    change _ ≤ Real.log (fullSum (N m) a b) / (N m:ℝ)^2
    exact le_trans (by field_simp; exact le_rfl) (div_le_div_of_nonneg_right e (sq_nonneg _))
  · filter_upwards [hn.eventually (eventually_ge_atTop 2)] with m hm
    have pos : 0 < spectrum (N m) a b := lt_of_lt_of_le zero_lt_one (spectrum_one _ _ _)
    have pos' : 0 < spectrum (N m+2) a b := lt_of_lt_of_le zero_lt_one (spectrum_one _ _ _)
    have np : 0 < (N m:ℝ) := by positivity
    have e := Real.log_le_log ((pow_pos pos _).trans_le (lo (N m) hm)) (hi (N m))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_mul hc.ne' pos'.ne'] at e
    apply le_trans (div_le_div_of_nonneg_right e (sq_nonneg (N m:ℝ)))
    simp only [Nat.cast_add,Nat.cast_ofNat,C]
    field_simp
    exact le_of_eq (by ring)

end DiamondDimerizationEntropy.Honey
