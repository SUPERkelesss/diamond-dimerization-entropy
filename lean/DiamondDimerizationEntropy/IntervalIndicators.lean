module

/- Adapted from ice-residual-entropy/lean/IceEntropy/IntervalIndicators.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.IntervalDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.PiSystem

@[expose] public section
namespace DiamondDimerizationEntropy.IntervalIndicators
open MeasureTheory IntervalDensity Set Filter Topology
noncomputable section

def ind (s : Set ℝ) := s.indicator (fun _ => (1:ℝ))

variable {G : Functional} {u v D : ℝ} (h : Dominated G u v D)
  (hu : u < v) (hD : 0 ≤ D)

theorem deriv_integrable (hg : Dominated G u v D) (hl : u ≤ v) (hd : 0 ≤ D) :
    IntegrableOn (deriv (K G u)) (Icc u v) := by
  have ha : AbsolutelyContinuousOnInterval (K G u) u v := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨D,hd⟩)
    rw [uIcc_of_le hl]
    exact lipschitz hg hd
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hl).mp ha.intervalIntegrable_deriv

include h

theorem ind_bound {s : Set ℝ} (hs : MeasurableSet s) :
    |G (ind s)| ≤ D * ∫ _x in s, (1:ℝ) ∂volume.restrict (Icc u v) := by
  have e : (fun x => |ind s x|) = ind s := by
    funext x
    by_cases hx : x ∈ s <;> simp [ind,hx]
  have hh := h (ind s) (measurable_const.indicator hs)
    ⟨1,fun x _ => by by_cases hx : x ∈ s <;> simp [ind,hx]⟩
  rw [e,ind,integral_indicator hs] at hh
  exact hh

theorem clip {s : Set ℝ} (hs : MeasurableSet s) :
    G (ind s) = G (ind (s ∩ Icc u v)) := by
  have hh := ind_bound h (hs.diff (hs.inter (measurableSet_Icc (a := u) (b := v))))
  have e : (s \ (s ∩ Icc u v)) ∩ Icc u v = ∅ := by ext; simp
  rw [Measure.restrict_restrict (hs.diff (hs.inter measurableSet_Icc)),e] at hh
  have hz : G (ind (s \ (s ∩ Icc u v))) = 0 := by simpa using hh
  rw [ind,indicator_sdiff inter_subset_left,map_sub] at hz
  exact sub_eq_zero.mp hz

theorem countable_additive (s : ℕ → Set ℝ) (hd : Pairwise (Function.onFun Disjoint s))
    (hm : ∀ i, MeasurableSet (s i)) :
    HasSum (fun i => G (ind (s i))) (G (ind (⋃ i, s i))) := by
  let μ := volume.restrict (Icc u v)
  have hi : Integrable (fun _ => (1:ℝ)) μ :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have ht := hasSum_integral_iUnion hm hd hi.integrableOn
  have ht' : Tendsto (fun F : Finset ℕ => D * ((∫ _x in ⋃ i, s i, (1:ℝ) ∂μ) -
      ∑ i ∈ F, ∫ _x in s i, (1:ℝ) ∂μ)) atTop (𝓝 0) := by
    have ht₁ : Tendsto (fun F : Finset ℕ => ∑ i ∈ F, ∫ _x in s i, (1:ℝ) ∂μ)
        atTop (𝓝 (∫ _x in ⋃ i, s i, (1:ℝ) ∂μ)) := ht
    simpa using (ht₁.const_sub (∫ _x in ⋃ i, s i, (1:ℝ) ∂μ)).const_mul D
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => norm_nonneg _) ?_
  intro F
  let U := ⋃ i ∈ F, s i
  have hU : MeasurableSet U := F.measurableSet_biUnion fun i _ => hm i
  have sub : U ⊆ ⋃ i, s i := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i,hi⟩
  have eq : ind U = ∑ i ∈ F, ind (s i) := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ U
    · obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp hx
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [ind,hx,hx']
      · intro j _ hji
        have hne : x ∉ s j := fun hj => Set.disjoint_left.mp (hd hji) hj hx'
        simp [ind,hne]
    · rw [Finset.sum_eq_zero]
      · simp [ind,hx]
      intro i hi
      have hne : x ∉ s i := fun hxi => hx (mem_iUnion₂.mpr ⟨i,hi,hxi⟩)
      simp [ind,hne]
  have bound := ind_bound h ((MeasurableSet.iUnion hm).diff hU)
  have sum : (∫ _x in U, (1:ℝ) ∂μ) = ∑ i ∈ F, ∫ _x in s i, (1:ℝ) ∂μ :=
    integral_biUnion_finset F (fun i _ => hm i) (fun _ _ _ _ hij => hd hij)
      (fun _ _ => hi.integrableOn)
  have e : ind ((⋃ i, s i) \ U) = ind (⋃ i, s i) - ind U := indicator_sdiff sub _
  rw [e,map_sub,eq,map_sum,setIntegral_sdiff hU hi.integrableOn sub,sum] at bound
  dsimp only
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact bound

include hu hD

theorem set_representation {A : Set ℝ} (hA : MeasurableSet A) :
    G (ind A) = ∫ x in A, deriv (K G u) x ∂volume.restrict (Icc u v) := by
  have hi := deriv_integrable h hu.le hD
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => G (ind s) = ∫ x in s, deriv (K G u) x ∂volume.restrict (Icc u v))
    (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_ ?_ ?_ A hA
  · simp [ind]
    exact map_zero G
  · rintro _ ⟨x,rfl⟩
    rw [clip h measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    have eq : Iic x ∩ Icc u v = Icc u (min x v) := by
      ext z
      simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
      tauto
    rw [eq]
    rcases le_or_gt u (min x v) with hx|hx
    · exact representation h hD le_rfl hx (min_le_right _ _)
    · simp [Icc_eq_empty_of_lt hx,ind]
      exact map_zero G
  · intro s hs ih
    have total : G (ind univ) = ∫ x in Icc u v, deriv (K G u) x := by
      rw [clip h MeasurableSet.univ,univ_inter]
      exact representation h hD le_rfl hu.le le_rfl
    have eq : ind sᶜ = ind univ - ind s := by
      funext x
      by_cases hx : x ∈ s <;> simp [ind,hx]
    rw [eq,map_sub,total,ih]
    exact sub_eq_iff_eq_add'.mpr (integral_add_compl hs hi).symm
  · intro s hd hm ih
    have hg := countable_additive h s hd hm
    simp_rw [ih] at hg
    exact hg.unique (hasSum_integral_iUnion hm hd hi.integrableOn)

theorem representation_indicator {A : Set ℝ} (hA : MeasurableSet A) :
    G (A.indicator (fun _ => 1)) =
      ∫ x in Icc u v, A.indicator (fun _ => (1:ℝ)) x * deriv (K G u) x := by
  have eq (x : ℝ) : A.indicator (fun _ => (1:ℝ)) x * deriv (K G u) x =
      A.indicator (deriv (K G u)) x := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [eq]
  rw [integral_indicator hA]
  exact set_representation h hu hD hA

end
end DiamondDimerizationEntropy.IntervalIndicators
