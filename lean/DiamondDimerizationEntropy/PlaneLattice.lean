module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneLattice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PlaneClass
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-! Lattice and midpoint operations for admissible physical heights.
At a contact point the derivatives of two ordered functions agree
whenever both derivatives exist. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Filter LogGeometry SlabIntegral PlaneGradient
noncomputable section

variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}

theorem Lip.min (h : Lip a b U) (g : Lip a b V) : Lip a b (U ⊓ V) := by
  constructor
  · intro s t z
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h.x s t z) (g.x s t z))
  · intro x s t
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (h.z x s t) (g.z x s t))

theorem Lip.max (h : Lip a b U) (g : Lip a b V) : Lip a b (U ⊔ V) := by
  constructor
  · intro s t z
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h.x s t z) (g.x s t z))
  · intro x s t
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (h.z x s t) (g.z x s t))

theorem Lip.mid (h : Lip a b U) (g : Lip a b V) :
    Lip a b (fun p => (U p + V p)/2) := by
  have aux {x y z w c : ℝ} (hx : |x-y| ≤ c) (hz : |z-w| ≤ c) :
      |(x+z)/2-(y+w)/2| ≤ c := by
    obtain ⟨xl,xu⟩ := abs_le.mp hx
    obtain ⟨zl,zu⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨fun s t z => aux (h.x s t z) (g.x s t z),
    fun x s t => aux (h.z x s t) (g.z x s t)⟩

private theorem local_lip (h : Lip a b U) : LocallyLipschitz U := by
  have hx := h.x 1 0 0
  have hz := h.z 0 1 0
  simp only [sub_zero,abs_one,mul_one] at hx hz
  exact h.loc ((abs_nonneg _).trans hx) ((abs_nonneg _).trans hz)

theorem slope_mid (h : Lip a b U) (g : Lip a b V) :
    ∀ᵐ p ∂μ, slope (fun x => (U x + V x)/2) p =
      (((slope U p).1 + (slope V p).1)/2,((slope U p).2 + (slope V p).2)/2) := by
  filter_upwards [grad_slope (local_lip h),grad_slope (local_lip g)] with p hp gp
  have dx := (hp.1.add gp.1).div_const (2:ℝ)
  have dz := (hp.2.add gp.2).div_const (2:ℝ)
  apply Prod.ext
  · exact dx.deriv
  · change -deriv _ _ = _
    rw [show deriv (fun z => (U (p.1,z)+V (p.1,z))/2) p.2 =
      (-(slope U p).2 + -(slope V p).2)/2 from dz.deriv]
    dsimp
    linarith

private theorem touch {f g : ℝ → ℝ} {x s t : ℝ}
    (hf : HasDerivAt f s x) (hg : HasDerivAt g t x)
    (le : ∀ y, f y ≤ g y) (eq : f x = g x) : s = t := by
  have h : IsLocalMax (f - g) x := Eventually.of_forall fun y => by
    change f y - g y ≤ f x - g x
    rw [eq,sub_self]
    exact sub_nonpos.mpr (le y)
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero (hf.sub hg))

theorem slope_contact (h : Lip a b U) (g : Lip a b V) (le : U ≤ V) :
    ∀ᵐ p ∂μ, U p = V p → slope U p = slope V p := by
  filter_upwards [grad_slope (local_lip h),grad_slope (local_lip g)] with p hp gp
  intro eq
  exact Prod.ext (touch hp.1 gp.1 (fun x => le (x,p.2)) eq)
    (neg_injective (touch hp.2 gp.2 (fun z => le (p.1,z)) eq))

theorem cost_lattice (L : P → ℝ) (h : Lip a b U) (g : Lip a b V) :
    ∀ᵐ p ∂μ, cost L (U ⊓ V) p + cost L (U ⊔ V) p = cost L U p + cost L V p := by
  filter_upwards [slope_contact (h.min g) h inf_le_left,
    slope_contact (h.min g) g inf_le_right,slope_contact h (h.max g) le_sup_left,
    slope_contact g (h.max g) le_sup_right] with p hl hr hu hv
  simp only [cost,Function.comp_apply]
  rcases le_total (U p) (V p) with hn|hn
  · rw [hl (min_eq_left hn),hv (max_eq_right hn).symm]
  · rw [hr (min_eq_right hn),hu (max_eq_left hn).symm,add_comm]

theorem lattice (m : Material a b L) (h : Lip a b U) (g : Lip a b V)
    (fu : FiniteCost L Ω U) (fv : FiniteCost L Ω V) :
    FiniteCost L Ω (U ⊓ V) ∧ FiniteCost L Ω (U ⊔ V) ∧
      energy L Ω (U ⊓ V) + energy L Ω (U ⊔ V) = energy L Ω U + energy L Ω V := by
  have eq := ae_restrict_of_ae (s := Ω) (cost_lattice L h g)
  unfold FiniteCost IntegrableOn at *
  have lo : Integrable (cost L (U ⊓ V)) (μ.restrict Ω) := by
    apply (fu.add fv).mono' (measurable_cost m (h.min g)).aestronglyMeasurable
    filter_upwards [eq] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative m (h.min g) p),Pi.add_apply,← hp]
    exact le_add_of_nonneg_right (nonnegative m (h.max g) p)
  have hi : Integrable (cost L (U ⊔ V)) (μ.restrict Ω) := by
    apply (fu.add fv).mono' (measurable_cost m (h.max g)).aestronglyMeasurable
    filter_upwards [eq] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegative m (h.max g) p),Pi.add_apply,← hp]
    exact le_add_of_nonneg_left (nonnegative m (h.min g) p)
  refine ⟨lo,hi,?_⟩
  unfold energy
  rw [← integral_add lo hi,← integral_add fu fv]
  exact integral_congr_ae eq

end
end DiamondDimerizationEntropy.PlaneClass
