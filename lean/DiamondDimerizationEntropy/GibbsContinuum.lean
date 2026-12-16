module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsContinuum.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsEntropy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Filter Topology

private theorem extrapolate {a : Tilt} (ha : a ∈ domain) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ b in 𝓝[domain] a, (fun i => a i + (b i-a i)/t) ∈ domain := by
  have coord (i : Fin 4) : ∀ᶠ b in 𝓝[domain] a,
      0 ≤ a i + (b i-a i)/t ∧ a i + (b i-a i)/t ≤ 1 := by
    have lim : Tendsto (fun b : Tilt => a i + (b i-a i)/t) (𝓝[domain] a) (𝓝 (a i)) := by
      have c : Continuous (fun b : Tilt => a i + (b i-a i)/t) := by fun_prop
      simpa using (c.continuousWithinAt (x := a) (s := domain)).tendsto
    apply Eventually.and
    · rcases (ha.1 i).1.eq_or_lt with e|lt
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [← e,zero_add,sub_zero]
        exact div_nonneg (hb.1 i).1 ht.le
      exact lim.eventually (le_mem_nhds lt)
    · rcases (ha.1 i).2.eq_or_lt with e|lt
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [e]
        exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hb.1 i).2) ht.le)
      exact lim.eventually (ge_mem_nhds lt)
  filter_upwards [eventually_all.mpr coord,self_mem_nhdsWithin] with b h hb
  refine ⟨h,?_⟩
  rw [sum_add_distrib,← sum_div,sum_sub_distrib,ha.2,hb.2,sub_self,zero_div,add_zero]

theorem entropy_continuous : ContinuousOn entropy domain := by
  intro a ha
  refine tendsto_order.mpr ⟨?_,fun y hy => entropy_usc a ha y hy⟩
  intro y hy
  have lim : Tendsto (fun t : ℝ => (1-t)*entropy a) (𝓝[>] 0) (𝓝 (entropy a)) := by
    have c : Continuous (fun t : ℝ => (1-t)*entropy a) := by fun_prop
    simpa using (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',low⟩ := (pos.and (small.and (lim.eventually (lt_mem_nhds hy)))).exists
  filter_upwards [extrapolate ha ht] with b hb
  let q : Tilt := fun i => a i + (b i-a i)/t
  have eq : mix (1-t) t a q = b := by
    funext i
    simp only [mix,q,mul_add,mul_div_cancel₀ _ ht.ne']
    ring
  have le := entropy_mix ha hb (sub_nonneg.mpr ht'.le) ht.le (by ring)
  rw [eq] at le
  exact low.trans_le ((le_add_of_nonneg_right (mul_nonneg ht.le (entropy_nonneg hb))).trans le)

end DiamondDimerizationEntropy.PairGraph
