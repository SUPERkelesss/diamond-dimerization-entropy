module

public import DiamondDimerizationEntropy.DimerOrder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

open StripFlux (rect total current)
open DimerCost (A lift)
open ThermodynamicLimit

theorem Solved.rect_current (s : Solved f U) (a b t : ℝ) :
    cost observedQ U =ᵐ[μ.restrict (rect a b t)] current A (field U) := by
  have h : Patch.Admissible (rect a b t) U (field U) :=
    ⟨s.loc,s.flux.meas,s.flux.mem,s.flux.grad_on⟩
  exact (slope_admissible h).mono fun _ eq => congrArg observedQ eq

theorem Solved.slice (s : Solved f U) (l t : ℝ) :
    energy observedQ (rect l (l+1) t) U =
    ∫ z in Icc (0:ℝ) t, ∫ x in l..l+1, cost observedQ U (x,z) := by
  have i : IntegrableOn (cost observedQ U) (rect l (l+1) t) μ :=
    Integrable.congr (s.flux.iq lift) (s.rect_current l (l+1) t).symm
  unfold IntegrableOn rect μ at i
  unfold energy rect μ
  rw [← Measure.prod_restrict] at i ⊢
  rw [integral_prod_symm _ i]
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
    integral_Icc_eq_integral_Ioc]

theorem Solved.observation (s : Solved f U) (t : ℝ) :
    total A (field U) t = energy observedQ (ScalarGrid.box t) U := by
  have m : μ.restrict (ScalarGrid.box t) = μ.restrict (rect 0 1 t) := by
    unfold ScalarGrid.box rect μ
    rw [← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := 1)),
      Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume) (a := (0:ℝ)) (b := t))]
  have eq : energy observedQ (ScalarGrid.box t) U = energy observedQ (rect 0 (0+1) t) U := by
    rw [energy,energy,m,zero_add]
  have e : total A (field U) t = energy observedQ (rect (-1/4) (-1/4+1) t) U := by
    rw [show (-1/4:ℝ)+1 = 3/4 by norm_num]
    exact integral_congr_ae (s.rect_current _ _ _).symm
  rw [e,eq,s.slice,s.slice]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  have h : Function.Periodic (fun x => cost observedQ U (x,z)) 1 :=
    fun x => s.period.cost_add _ x z
  exact h.intervalIntegral_add_eq _ _

theorem Solved.nonpositive (s : Solved f U) (he : sIh ≤ sIc) {i : ℕ} (o : Odd i) :
    total A (field U) (1/(i:ℝ)) ≤ 0 := by
  obtain ⟨V,v,l⟩ := obtain_solution he s.toCandidate o
  rw [s.observation,s.unique v]
  exact l

theorem small_odd {δ : ℝ} (p : 0 < δ) : ∃ i : ℕ, Odd i ∧ 0 < 1/(i:ℝ) ∧ 1/(i:ℝ) ≤ δ := by
  have l : Tendsto (fun n : ℕ => 1/((2*n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp
      (tendsto_atTop_mono (fun n => (show n ≤ 2*n+1 by omega)) tendsto_id)
  obtain ⟨n,h⟩ := (l.eventually (ge_mem_nhds p)).exists
  exact ⟨_,⟨n,rfl⟩,by positivity,h⟩

theorem Solved.excludes_insertion (s : Solved f U) (he : sIh ≤ sIc) {ρ : ℝ}
    (h : StripFlux.Inserted U ρ) : False := by
  have hp := h.pos
  obtain ⟨K,k,l⟩ := StripFlux.estimate lift s.flux h
    (show 0 < ρ/144 by positivity)
  obtain ⟨i,o,t,z⟩ := small_odd (show 0 < min ρ ((ρ/288)/(4+2*K)) by positivity)
  have a := (le_div_iff₀ (by positivity : 0 < 4+2*K)).mp (le_min_iff.mp z).2
  have b := l _ ⟨t.le,(le_min_iff.mp z).1⟩
  linarith only [b,s.nonpositive he o,mul_le_mul_of_nonneg_right a t.le,mul_pos hp t]

end
end DiamondDimerizationEntropy.DimerPlane
