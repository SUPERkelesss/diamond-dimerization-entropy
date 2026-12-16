module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PlaneClass.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PhysicalPatch
public import DiamondDimerizationEntropy.WeakEnergy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
Physical plane problems. Heights are extended across the lower boundary
to keep coordinate bounds global. Two extensions with the same values
in the open set are interchangeable in the energy there.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.PlaneClass
open MeasureTheory Filter Topology Set LogGeometry SlabIntegral AngularDomination
open PlaneGradient
noncomputable section

structure Lip (a b : ℝ) (U : P → ℝ) : Prop where
  x : ∀ s t z, |U (s,z)-U (t,z)| ≤ a*|s-t|
  z : ∀ x s t, |U (x,s)-U (x,t)| ≤ b*|s-t|

structure Material (a b : ℝ) (L : P → ℝ) : Prop where
  x : 0 < a
  z : 0 < b
  cont : Continuous L
  nonneg : ∀ p ∈ rect a b, 0 ≤ L p

def cost (L : P → ℝ) (U : P → ℝ) := L ∘ slope U

def FiniteCost (L : P → ℝ) (Ω : Set P) (U : P → ℝ) : Prop :=
  IntegrableOn (cost L U) Ω μ

def energy (L : P → ℝ) (Ω : Set P) (U : P → ℝ) := ∫ p in Ω, cost L U p ∂μ

def cell (w : ℝ) : Set P := Ico (0:ℝ) w ×ˢ Ioi (0:ℝ)

def Period (w m : ℝ) (U : P → ℝ) : Prop :=
  ∀ x z, U (x+w,z) = U (x,z)+m

def Fixed (f : ℝ → ℝ) (U : P → ℝ) : Prop := ∀ x, U (x,0) = f x

def Least (L : P → ℝ) (Ω : Set P) (A : Set (P → ℝ)) (U : P → ℝ) : Prop :=
  U ∈ A ∧ FiniteCost L Ω U ∧ ∀ V ∈ A, FiniteCost L Ω V → energy L Ω U ≤ energy L Ω V

variable {a b : ℝ} {U V : P → ℝ} {L : P → ℝ} {Ω : Set P}

theorem Lip.lipschitz (h : Lip a b U) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LipschitzWith ⟨a+b,add_nonneg ha hb⟩ U := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [Real.dist_eq]
  have hx : |p.1-q.1| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact le_max_left _ _
  have hz : |p.2-q.2| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact le_max_right _ _
  refine (abs_sub_le _ (U (q.1,p.2)) _).trans ?_
  change _ ≤ (a+b) * dist p q
  rw [add_mul]
  exact add_le_add ((h.x _ _ _).trans (mul_le_mul_of_nonneg_left hx ha))
    ((h.z _ _ _).trans (mul_le_mul_of_nonneg_left hz hb))

theorem Lip.loc (h : Lip a b U) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LocallyLipschitz U := PlaneGradient.locally ha hb h.x h.z

theorem Lip.mem (h : Lip a b U) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : P) :
    slope U p ∈ rect a b := slope_mem ha hb h.x h.z p

theorem of_range (h : LocallyLipschitz U) (e : ∀ᵐ p ∂μ, slope U p ∈ rect a b) : Lip a b U := by
  refine ⟨CoordinateBounds.horizontal h (e.mono fun _ h => h.1),CoordinateBounds.vertical h ?_⟩
  filter_upwards [e] with p hp
  simpa only [PlaneGradient.slope,abs_neg] using hp.2

theorem measurable_cost (m : Material a b L) (h : Lip a b U) : Measurable (cost L U) :=
  m.cont.measurable.comp (measurable_slope (h.loc m.x.le m.z.le))

theorem nonnegative (m : Material a b L) (h : Lip a b U) (p : P) : 0 ≤ cost L U p :=
  m.nonneg _ (h.mem m.x.le m.z.le p)

theorem nonnegative_energy (m : Material a b L) (Ω : Set P) (h : Lip a b U) :
    0 ≤ energy L Ω U := integral_nonneg (nonnegative m h)

theorem bounded_energy (m : Material a b L) (h : Lip a b U)
    (hΩ : μ Ω < ⊤) : FiniteCost L Ω U := by
  obtain ⟨B,hB⟩ := (LogLocal.compact_rect a b).exists_bound_of_continuousOn m.cont.continuousOn
  exact IntegrableOn.of_bound hΩ (measurable_cost m h).aestronglyMeasurable B
    (.of_forall fun p => hB _ (h.mem m.x.le m.z.le p))

theorem Lip.limit {F : ℕ → P → ℝ} (h : ∀ n, Lip a b (F n))
    (lim : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (U p))) : Lip a b U :=
  ⟨fun x y z => le_of_tendsto ((lim (x,z)).sub (lim (y,z))).abs
    (.of_forall fun n => (h n).x _ _ _),
    fun x y z => le_of_tendsto ((lim (x,y)).sub (lim (x,z))).abs
      (.of_forall fun n => (h n).z _ _ _)⟩

theorem cell_measurable (w : ℝ) : MeasurableSet (cell w) :=
  measurableSet_Ico.prod measurableSet_Ioi

end
end DiamondDimerizationEntropy.PlaneClass
