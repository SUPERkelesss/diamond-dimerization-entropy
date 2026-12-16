module

public import DiamondDimerizationEntropy.WeightedSquare
public import DiamondDimerizationEntropy.Corner
public import DiamondDimerizationEntropy.AngularDomination

/-!
# Heights with the same bottom and increment

The excess is taken over just one horizontal period, all the way to infinity.
For two minimizers it is enough that the midpoint does no better than their
average. Equality at each point puts the two slopes on the same sloping
side unless they agree. The resulting determinant is exactly the one
annihilated by the cylinder identity.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Cylinder
open Set Filter Topology MeasureTheory SlabIntegral AngularCorner
noncomputable section

def strip : Set Pt := Icc (0:ℝ) 1 ×ˢ Ioi (0:ℝ)
def mid (a b : Pt) : Pt := ((a.1+b.1)/2,(a.2+b.2)/2)
def Touch (a b : Pt) : Prop := a = b ∨
  (a.1+a.2 = 1 ∧ b.1+b.2 = 1) ∨ (a.1-a.2 = 1 ∧ b.1-b.2 = 1)

def Curvature (F : Pt → ℝ) : Prop :=
  ∀ a ∈ triangle, ∀ b ∈ triangle, ¬ Touch a b → F (mid a b) < (F a+F b)/2

theorem Curvature.offSides {F : Pt → ℝ} (c : Curvature F) : StrictOffSides F := by
  intro a ha b hb ne hs ht
  apply c a ha b hb
  rintro (rfl|h|h)
  · exact ne rfl
  · exact hs h
  · exact ht h

variable {H G F : Pt → ℝ} {a b : Pt} {U V : Pt → Pt}

theorem cost_mid (hf : ConvexOn ℝ triangle F) (ha : a ∈ triangle)
    (hb : b ∈ triangle) : F (mid a b) ≤ (F a + F b) / 2 := by
  have le := hf.2 ha hb (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have eq : (1/2:ℝ) • a + (1/2:ℝ) • b = mid a b := by
    ext <;> simp [mid] <;> ring
  rw [eq,smul_eq_mul,smul_eq_mul] at le
  linarith

theorem contact {ν : Measure Pt} (hf : ConvexOn ℝ triangle F) (hc : Curvature F)
    (adm : ∀ᵐ p ∂ν, U p ∈ triangle ∧ V p ∈ triangle)
    (hu : Integrable (fun p => F (U p)) ν) (hv : Integrable (fun p => F (V p)) ν)
    (hm : Integrable (fun p => F (mid (U p) (V p))) ν)
    (optimal : ((∫ p, F (U p) ∂ν) + (∫ p, F (V p) ∂ν))/2 ≤
      ∫ p, F (mid (U p) (V p)) ∂ν) : ∀ᵐ p ∂ν, Touch (U p) (V p) := by
  let d := fun p => (F (U p)+F (V p))/2 - F (mid (U p) (V p))
  have hd : Integrable d ν := ((hu.add hv).div_const 2).sub hm
  have nn : 0 ≤ᵐ[ν] d := by
    filter_upwards [adm] with p hp
    exact sub_nonneg.mpr (cost_mid hf hp.1 hp.2)
  have eq : ∫ p, d p ∂ν = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    unfold d
    have hi : Integrable (fun p => (F (U p)+F (V p))/2) ν := (hu.add hv).div_const 2
    rw [integral_sub hi hm,integral_div,integral_add hu hv]
    exact sub_nonpos.mpr optimal
  filter_upwards [adm,(integral_eq_zero_iff_of_nonneg_ae nn hd).mp eq] with p hp he
  by_contra hn
  exact (sub_pos.mpr (hc _ hp.1 _ hp.2 hn)).ne' he

def complement (H G : Pt → ℝ) (p : Pt) := p.1 - (H p+G p)/2

theorem tangent_of_contact {p : Pt} (ha : a ∈ triangle) (hb : b ∈ triangle)
    (hu : Grad H p a.1 (-a.2)) (hv : Grad G p b.1 (-b.2)) (ht : Touch a b) :
    Tangent (complement H G) (H-G) p := by
  obtain ⟨_,ha₁,ha₂⟩ := ha
  obtain ⟨_,hb₁,hb₂⟩ := hb
  refine ⟨1-(a.1+b.1)/2,(a.2+b.2)/2,a.1-b.1,-a.2+b.2,⟨?_,?_⟩,⟨?_,?_⟩,
    by linarith,Corner.wedge_zero ?_,fun he => by linarith⟩
  · exact (hasDerivAt_id' p.1).sub ((hu.1.add hv.1).div_const 2)
  · rw [show (a.2+b.2)/2 = 0-(-a.2 + -b.2)/2 by ring]
    exact (hasDerivAt_const p.2 p.1).sub ((hu.2.add hv.2).div_const 2)
  · exact hu.1.sub hv.1
  · rw [show -a.2+b.2 = -a.2 - -b.2 by ring]
    exact hu.2.sub hv.2
  · rcases ht with rfl|h
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr h

/-- Both heights are extended below zero by their common boundary values.
Only slope data in the open half-cylinder are used. -/
theorem unique {b₀ : ℝ} (lh : LocallyLipschitz H) (lg : LocallyLipschitz G)
    (ph : ∀ p, H (X 1 p) = H p+b₀) (pg : ∀ p, G (X 1 p) = G p+b₀)
    (bottom : ∀ p, p.2 ≤ 0 → H p = G p)
    (hf : ConvexOn ℝ triangle F) (hc : Curvature F)
    (adm : ∀ᵐ p ∂μ.restrict strip, U p ∈ triangle ∧ V p ∈ triangle ∧
      Grad H p (U p).1 (-(U p).2) ∧ Grad G p (V p).1 (-(V p).2))
    (hu : Integrable (fun p => F (U p)) (μ.restrict strip))
    (hv : Integrable (fun p => F (V p)) (μ.restrict strip))
    (hm : Integrable (fun p => F (mid (U p) (V p))) (μ.restrict strip))
    (optimal : ((∫ p in strip, F (U p) ∂μ) + (∫ p in strip, F (V p) ∂μ))/2 ≤
      ∫ p in strip, F (mid (U p) (V p)) ∂μ)
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) : H (x,z) = G (x,z) := by
  have ht := contact hf hc (adm.mono fun _ h => ⟨h.1,h.2.1⟩) hu hv hm optimal
  have pair : Pair (complement H G) (H-G) := by
    refine ⟨?_,lh.sub lg,⟨1-b₀,?_⟩,?_,?_,?_⟩
    · unfold complement
      simp only [div_eq_mul_inv]
      exact (show ContDiff ℝ 1 (fun p : Pt => p.1) by fun_prop).locallyLipschitz.sub
        (LogGeometry.lip_mul (lh.add lg) (LocallyLipschitz.const _))
    · intro p
      unfold complement
      rw [ph,pg]
      simp only [X]
      ring
    · intro p
      simp only [Pi.sub_apply,ph,pg]
      ring
    · intro p hp
      exact sub_eq_zero.mpr (bottom p hp)
    · filter_upwards [ae_imp_of_ae_restrict adm,ae_imp_of_ae_restrict ht] with p ha he hu hv
      have hp : p ∈ strip := ⟨hu,hv⟩
      obtain ⟨hu',hv',h₁,h₂⟩ := ha hp
      exact tangent_of_contact hu' hv' h₁ h₂ (he hp)
  exact sub_eq_zero.mp (vanish pair hx hz)

end
end DiamondDimerizationEntropy.Cylinder
