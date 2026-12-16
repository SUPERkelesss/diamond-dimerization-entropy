import DiamondDimerizationEntropy.MeshBlend

/-!
Linear cutoff in the dimer simplex.  The slow row may have zero
horizontal occupations.  The transport equation in the paper gives
the error d in the coefficient of that row.  This file checks the
bounded correction, the top seam, the divergence algebra and the
pointwise cost estimate, using the actual dimer entropy.
-/
namespace DiamondDimerizationEntropy.ShortPatch
open PairGraph (Tilt domain mix bulkP mix_mem)
open Prism (charge charge_bounds bulk_nonneg)
open Mesh (charge_mix)
noncomputable section

/-- Multiply the three horizontal entries by 1+k and balance the last one. -/
def scaleH (a : Tilt) (k : ℝ) : Tilt :=
  fun i => (1+k)*a i - if i = 3 then k else 0

theorem scale_mem {a : Tilt} (ha : a ∈ domain) {k : ℝ} (hk : |k| ≤ a 3) :
    scaleH a k ∈ domain := by
  have hsum : ∑ i, scaleH a k i = 1 := by
    simp only [scaleH, Finset.sum_sub_distrib, ← Finset.mul_sum, ha.2]
    simp
  have pos (i) : 0 ≤ scaleH a k i := by
    by_cases h : i = 3
    · rw [h, scaleH, ite_eq_left rfl]
      have b := mul_le_mul_of_nonneg_right (le_trans (le_abs_self k) hk)
        (sub_nonneg.mpr (ha.1 3).2)
      nlinarith [sq_nonneg (a 3)]
    rw [scaleH, ite_eq_right h, sub_zero]
    exact mul_nonneg (by linarith [(ha.1 3).2, (abs_le.mp hk).1]) (ha.1 i).1
  refine ⟨fun i => ⟨pos i, ?_⟩, hsum⟩
  rw [← hsum]
  exact Finset.single_le_sum (f := scaleH a k) (fun j _ => pos j) (Finset.mem_univ _)

def patch (a v : Tilt) (χ d : ℝ) : Tilt :=
  fun i => (1-χ+d)*a i + χ*v i - if i = 3 then d else 0

theorem row {a v : Tilt} (ha : a ∈ domain) (hv : v ∈ domain) {χ d ε r : ℝ}
    (hs : r ≤ a 3) (hp : 0 < ε) (he : ε ≤ 1)
    (hχ : 0 ≤ χ) (rim : χ ≤ 1-ε) (err : |d| ≤ r*ε^2) :
    patch a v χ d ∈ domain ∧
    charge (patch a v χ d) ≤ (1-χ)*charge a + χ*charge v + ε*bulkP 0 := by
  have h : 0 < 1-χ := by linarith
  let k := d/((1-χ)*ε)
  have small : |k| ≤ a 3 := by
    unfold k
    rw [abs_div, abs_of_pos (mul_pos h hp),
      div_le_iff₀ (mul_pos h hp)]
    apply err.trans
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ ε*ε)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hp.le) (ha.1 3).1)
  have eq : patch a v χ d =
      mix (1-χ) χ (mix (1-ε) ε a (scaleH a k)) v := by
    have hdk : (1-χ)*ε*k = d := mul_div_cancel₀ _ (mul_pos h hp).ne'
    conv => lhs; rw [← hdk]
    funext i
    simp only [patch, mix, scaleH]
    split <;> ring
  have hk := scale_mem ha small
  have hm := mix_mem ha hk (sub_nonneg.mpr he) hp.le (by ring)
  rw [eq]
  refine ⟨mix_mem hm hv h.le hχ (by ring), (charge_mix hm hv hχ (by linarith)).trans ?_⟩
  have b : charge (mix (1-ε) ε a (scaleH a k)) ≤ charge a + ε*bulkP 0 := by
    linarith only [charge_mix ha hk hp.le he, mul_nonneg hp.le (charge_bounds ha).1,
      mul_le_mul_of_nonneg_left (charge_bounds hk).2 hp.le]
  linarith only [mul_le_mul_of_nonneg_left b h.le, mul_nonneg hχ (mul_nonneg hp.le bulk_nonneg)]

/-- Coefficient error = terminal error plus the integrated source along a characteristic. -/
theorem error {r ρ χ δ ε I h : ℝ} (p : 0 < r) (a : r ≤ ρ) (lo : 0 ≤ χ) (hi : χ ≤ 1)
    (src : |I| ≤ h/r) (budget : |δ| + h ≤ r^2 * ε^2) :
    |χ*δ/ρ + I| ≤ r*ε^2 := by
  have pos : 0 < ρ := p.trans_le a
  have b : |χ*δ/ρ| ≤ |δ|/r := by
    rw [abs_div, abs_of_pos pos, abs_mul, abs_of_nonneg lo]
    apply (div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg δ) hi) pos.le).trans
    exact div_le_div_of_nonneg_left (abs_nonneg δ) p a
  refine (abs_add_le _ _).trans ((add_le_add b src).trans ?_)
  rw [← add_div, div_le_iff₀ p]
  linarith only [budget]

theorem seam {χ ρ R : ℝ} (h : 0 < ρ) :
    (1-χ+χ*(ρ-R)/ρ)*ρ + χ*R = ρ := by
  field_simp
  ring

/-- Product rule with k=-j, u=σ a₀. The four arguments of div are
the derivatives of the two input normal densities and transverse fluxes. -/
theorem balance {ρ u v χ d dy dz slope Sz Sy Vz Vx : ℝ}
    (slow : Sz + Sy = 0) (fast : Vz + Vx = 0)
    (transport : ρ*dz + u*dy = slope*(u-v)) :
    ((1-χ+d)*Sz + ρ*dz + χ*Vz) + χ*Vx +
      ((1-χ+d)*Sy + (dy-slope)*u + slope*v) = 0 := by
  linear_combination (1-χ+d)*slow + χ*fast + transport

#print axioms row
#print axioms error
#print axioms seam
#print axioms balance
end
end DiamondDimerizationEntropy.ShortPatch
