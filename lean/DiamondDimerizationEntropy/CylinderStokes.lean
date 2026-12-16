module

public import DiamondDimerizationEntropy.CylinderSum
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passing the exact finite-difference cancellation to Lipschitz functions.
The sign of the determinant can be used without choosing measurable
representatives of any second derivatives. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Cylinder
open Set Filter Topology MeasureTheory SlabIntegral
noncomputable section

variable {T a : ℝ} {f K Y : Pt → ℝ}

def box (T : ℝ) := Icc (-1:ℝ) 2 ×ˢ Icc (-1:ℝ) (T+2)

theorem shift_bound {C : NNReal} (hf : LipschitzOnWith C f (box T))
    {p : Pt} (hp : p ∈ slab T) (ha : |a| ≤ 1) :
    |f (X a p)-f p| ≤ C*|a| ∧ |f (Z a p)-f p| ≤ C*|a| := by
  have ha' := abs_le.mp ha
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hp
  have hb : p ∈ box T :=
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hx : X a p ∈ box T := by
    change p.1+a ∈ Icc (-1:ℝ) 2 ∧ p.2 ∈ Icc (-1:ℝ) (T+2)
    exact ⟨⟨by linarith,by linarith⟩,hb.2⟩
  have hz : Z a p ∈ box T := by
    change p.1 ∈ Icc (-1:ℝ) 2 ∧ p.2+a ∈ Icc (-1:ℝ) (T+2)
    exact ⟨hb.1,⟨by linarith,by linarith⟩⟩
  have h := lipschitzOnWith_iff_dist_le_mul.mp hf
  constructor
  · simpa [Prod.dist_eq,Real.dist_eq,X,abs_nonneg] using h _ hx _ hb
  · simpa [Prod.dist_eq,Real.dist_eq,Z,abs_nonneg] using h _ hz _ hb

theorem step_bound {B C : NNReal} (hk : LipschitzOnWith B K (box T))
    (hy : LipschitzOnWith C Y (box T)) {p : Pt} (hp : p ∈ slab T)
    (ha : 0 < a) (hb : a ≤ 1) : ‖detStep K Y a p‖ ≤ 2*(B:ℝ)*C := by
  obtain ⟨hx,hz⟩ := shift_bound hk hp (show |a| ≤ 1 by rwa [abs_of_pos ha])
  obtain ⟨ix,iz⟩ := shift_bound hy hp (show |-a| ≤ 1 by rwa [abs_neg,abs_of_pos ha])
  rw [abs_neg,abs_of_pos ha,abs_sub_comm] at ix iz
  rw [abs_of_pos ha] at hx hz
  rw [Real.norm_eq_abs,detStep,abs_div,abs_of_pos (sq_pos_of_pos ha),div_le_iff₀
    (sq_pos_of_pos ha)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have h := add_le_add (mul_le_mul hx iz (abs_nonneg _) (by positivity))
    (mul_le_mul hz ix (abs_nonneg _) (by positivity))
  exact h.trans_eq (by ring)

def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem step_range (n : ℕ) : 0 < step n ∧ step n ≤ 1 :=
  ⟨by unfold step; positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (show (1:ℝ) ≤ n+1 by simp) |>.trans (by norm_num)⟩

def Grad (U : Pt → ℝ) (p : Pt) (a b : ℝ) : Prop :=
  HasDerivAt (fun x => U (x,p.2)) a p.1 ∧ HasDerivAt (fun z => U (p.1,z)) b p.2

theorem step_limit {p : Pt} {kx kz yx yz : ℝ}
    (hk : Grad K p kx kz) (hy : Grad Y p yx yz) :
    Tendsto (fun n => detStep K Y (step n) p) atTop (𝓝 (kx*yz-kz*yx)) := by
  have ht : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htpos : Tendsto step atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun n => (step_range n).1⟩
  have htneg : Tendsto (fun n => -step n) atTop (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.neg,
      .of_forall fun n => neg_neg_of_pos (step_range n).1⟩
  have h := ((hk.1.tendsto_slope_zero_right.comp htpos).mul
    (hy.2.tendsto_slope_zero_left.comp htneg)).sub
      ((hk.2.tendsto_slope_zero_right.comp htpos).mul
        (hy.1.tendsto_slope_zero_left.comp htneg))
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply,smul_eq_mul,detStep,X,Z,inv_neg]
  ring

/-- An integral of forward/backward difference products is zero for every
step. The determinant of the partial derivatives is its dominated limit. -/
theorem stokes (ht : 0 ≤ T) (hk : LocallyLipschitz K) (hy : LocallyLipschitz Y)
    {b : ℝ} (pk : ∀ p, K (X 1 p) = K p + b) (py : ∀ p, Y (X 1 p) = Y p)
    (sy : ∀ p, p.2 ≤ 0 ∨ T ≤ p.2 → Y p = 0)
    (hg : ∀ᵐ p ∂μ.restrict (slab T), ∃ kx kz yx yz : ℝ,
       Grad K p kx kz ∧ Grad Y p yx yz ∧ f p = kx*yz-kz*yx) :
    IntegrableOn f (slab T) μ ∧ (∫ p in slab T, f p ∂μ) = 0 := by
  have hc : IsCompact (box T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hk.locallyLipschitzOn
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hy.locallyLipschitzOn
  let U := fun n => detStep K Y (step n)
  have hm (n : ℕ) : AEStronglyMeasurable (U n) (μ.restrict (slab T)) := by
    have h₁ := hk.continuous
    have h₂ := hy.continuous
    have h : Continuous (U n) := by unfold U detStep X Z; fun_prop
    exact h.aestronglyMeasurable
  let c := 2*(B:ℝ)*C
  have hi : IntegrableOn (fun _ => c) (slab T) μ :=
    on_slab _ continuous_const
  have hd (n : ℕ) : ∀ᵐ p ∂μ.restrict (slab T), ‖U n p‖ ≤ c := by
    filter_upwards [ae_restrict_mem (compact_slab T).measurableSet] with p hp
    exact step_bound hB hC hp (step_range n).1 (step_range n).2
  have hl : ∀ᵐ p ∂μ.restrict (slab T), Tendsto (fun n => U n p) atTop (𝓝 (f p)) := by
    filter_upwards [hg] with p hp
    obtain ⟨_,_,_,_,a,b,he⟩ := hp
    rw [he]
    exact step_limit a b
  constructor
  · apply Integrable.mono' hi (aestronglyMeasurable_of_tendsto_ae atTop hm hl)
    filter_upwards [hl,ae_all_iff.mpr hd] with p hp hh
    exact le_of_tendsto hp.norm (.of_forall hh)
  · have hlim := tendsto_integral_of_dominated_convergence (fun _ => c) hm hi hd hl
    refine tendsto_nhds_unique_of_forall hlim tendsto_const_nhds ?_
    intro n
    exact sum_zero ht (step_range n).1.le (step_range n).2 hk.continuous hy.continuous pk py sy

end
end DiamondDimerizationEntropy.Cylinder
