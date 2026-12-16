module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BoxLimit.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! Uniform surface error for rectangular boxes via common multiples. -/

@[expose] public section
namespace DiamondDimerizationEntropy.BoxLimit
open Filter Topology
noncomputable section

def error (C : ℝ) (a b h : ℕ) := C * (1/(a : ℝ) + 1/(b : ℝ) + 1/(h : ℝ))

def MultipleBound (f : ℕ → ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ u v w a b h : ℕ, 0 < u → 0 < v → 0 < w → 0 < a → 0 < b → 0 < h →
    |f (u*a) (v*b) (w*h) - f a b h| ≤ error C a b h

variable {C : ℝ} {f : ℕ → ℕ → ℕ → ℝ}

theorem compare (hf : MultipleBound f C) {a b h u v w : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    |f a b h - f u v w| ≤ error C a b h + error C u v w := by
  have first := hf u v w a b h hu hv hw ha hb hh
  have second := hf a b h u v w ha hb hh hu hv hw
  rw [Nat.mul_comm a u,Nat.mul_comm b v,Nat.mul_comm h w] at second
  rw [abs_sub_comm] at first
  exact (abs_sub_le _ (f (u*a) (v*b) (w*h)) _).trans (add_le_add first second)

theorem error_zero (C : ℝ) {A B H : ℕ → ℕ} (ha : Tendsto A atTop atTop)
    (hb : Tendsto B atTop atTop) (hh : Tendsto H atTop atTop) :
    Tendsto (fun n => error C (A n) (B n) (H n)) atTop (𝓝 0) := by
  have ht := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa only [error, Function.comp_apply, add_zero, mul_zero] using
    (((ht.comp ha).add (ht.comp hb)).add (ht.comp hh)).const_mul C

theorem exists_limit (_hc : 0 ≤ C) (hf : MultipleBound f C) :
    ∃ s : ℝ, (∀ a b h : ℕ, 0 < a → 0 < b → 0 < h →
      |f a b h - s| ≤ C * (1/(a : ℝ) + 1/(b : ℝ) + 1/(h : ℝ))) ∧
      ∀ A B H : ℕ → ℕ, Tendsto A atTop atTop → Tendsto B atTop atTop →
        Tendsto H atTop atTop → Tendsto (fun n => f (A n) (B n) (H n)) atTop (𝓝 s) := by
  have ez : Tendsto (fun n => error C n n n) atTop (𝓝 0) :=
    error_zero C tendsto_id tendsto_id tendsto_id
  have cp : CauchySeq (fun n => f n n n) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1
      ((eventually_gt_atTop (0 : ℕ)).and (ez.eventually_lt_const (half_pos he)))
    refine ⟨N,?_⟩
    intro m hm n hn
    obtain ⟨pm,em⟩ := hN m hm
    obtain ⟨pn,en⟩ := hN n hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (compare hf pm pm pm pn pn pn) (by linarith)
  obtain ⟨s,hs⟩ := cauchySeq_tendsto_of_complete cp
  have bound : ∀ a b h : ℕ, 0 < a → 0 < b → 0 < h → |f a b h - s| ≤ error C a b h := by
    intro a b h ha hb hh
    have ht := ez.const_add (error C a b h)
    rw [add_zero] at ht
    apply le_of_tendsto_of_tendsto ((hs.const_sub (f a b h)).abs) ht
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact compare hf ha hb hh hn hn hn
  refine ⟨s,bound,?_⟩
  intro A B H ha hb hh
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ha.eventually (eventually_gt_atTop 0), hb.eventually (eventually_gt_atTop 0),
    hh.eventually (eventually_gt_atTop 0), (error_zero C ha hb hh).eventually_lt_const he]
    with n pa pb ph small
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (bound _ _ _ pa pb ph) small

end
end DiamondDimerizationEntropy.BoxLimit
