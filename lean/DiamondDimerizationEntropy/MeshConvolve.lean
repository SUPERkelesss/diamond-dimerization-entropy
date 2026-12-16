module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshConvolve.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshEnergy

/-! Periodic horizontal smoothing commutes with the mesh divergence.
It is contractive for the integrated entropy cost. Only the pairing
of the bottom trace with the specified potential can be lost. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {σ : ℕ → Bool} {U : Flow G} {T : ℕ} {K g : G → ℝ} {ε δ c : ℝ}

def blur (K f : G → ℝ) (p : G) := 𝔼 z, K (p-z)*f z

def smooth (K : G → ℝ) (U : Flow G) : Flow G where
  b k := blur K (U.b k)
  j k := blur K (U.j k)
  q k := blur K (U.q k)

theorem diff_blur (K f : G → ℝ) (x p : G) :
    diff x (blur K f) p = blur K (diff x f) p := by
  have e : blur K f (p-x) = 𝔼 z, K (p-z)*f (z-x) :=
    Fintype.expect_equiv (Equiv.addRight x) _ _ (fun z => by
      simp only [Equiv.coe_addRight,add_sub_cancel_right]
      rw [show p-(z+x) = p-x-z by abel])
  rw [diff,e]
  simp only [blur,diff,mul_sub,expect_sub_distrib]

theorem Flow.Div.smooth (h : U.Div x y c T) (K : G → ℝ) : (Mesh.smooth K U).Div x y c T := by
  intro k hk p
  simp only [Mesh.smooth,diff_blur,blur,h k hk,← expect_add_distrib,mul_expect]
  refine expect_congr rfl fun z _ => ?_
  ring

namespace Kernel
variable (h : Kernel x y ε K)
include h

theorem weights (p : G) : Weights univ (fun z => K (p-z)) := ⟨fun _ _ => h.pos _,h.left _⟩

theorem grad {f : G → ℝ} (hf : ∀ p, |f p| ≤ 1) : Grad x y ε (blur K f) := by
  intro p v hv
  rw [blur,blur]
  refine abs_mean univ_nonempty fun z _ => ?_
  rw [← sub_mul,abs_mul,show p+v-z = p-z+v by abel]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf z)).trans (h.lip _ _ hv)

theorem row (U : Flow G) (σ : ℕ → Bool) (k : ℕ) (p : G) :
    (smooth K U).row σ k p = weighted univ (fun z => K (p-z)) (U.row σ k) := by
  have e : (𝔼 z, K (p-z)*(1/4)) = 1/4 := by rw [← expect_mul,h.left,one_mul]
  simp only [one_div] at e
  funext j
  unfold Flow.row
  cases σ k <;> fin_cases j <;>
    simp [marks,smooth,blur,weighted,mul_add,mul_sub,mul_neg,← mul_div_assoc,
      expect_add_distrib,expect_sub_distrib,expect_neg_distrib,← expect_div,e]

theorem energy_le (a : U.Admits σ T) : energy (smooth K U) σ T ≤ energy U σ T := by
  refine sum_le_sum fun k hk => ?_
  simp_rw [h.row]
  refine (expect_le_expect fun p _ => (h.weights p).convex (a := U.row σ k)
    (fun z _ => a k (mem_range.mp hk) z)).trans_eq ?_
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  rw [← expect_mul,h.right,one_mul]

theorem free (a : Free x y c σ T U) : Free x y c σ T (smooth K U) := by
  refine ⟨a.div.smooth K,?_,?_⟩
  · intro k hk p
    rw [h.row]
    exact (h.weights p).mem (fun z _ => a.ok k hk z)
  intro p
  refine (abs_expect_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (h.pos _)]
  exact (h.weights p).scalar (fun z _ => a.base z)

theorem sealed (a : Sealed x y c σ T U) : Sealed x y c σ T (smooth K U) :=
  ⟨h.free a.toFree,fun p => by simp [smooth,blur,a.top]⟩

theorem regular (a : U.Admits σ T) : (smooth K U).Smooth x y T ε := by
  intro k hk p v hv
  have b := h.grad (f := U.b (k+1)) fun p => (a.bounds hk p).1.trans (by norm_num)
  have j := h.grad (f := U.j k) fun p => (a.bounds hk p).2.1
  have q := h.grad (f := U.q k) fun p => (a.bounds hk p).2.2.trans (by norm_num)
  exact ⟨b p v hv,j p v hv,q p v hv⟩

omit h in
theorem gain_near (a : ∀ z, |U.b 0 z| ≤ 1) (q : Approx K g δ) :
    |gain (smooth K U) g - gain U g| ≤ δ := by
  simp only [gain,smooth,blur,mul_expect,← mul_assoc]
  rw [expect_comm]
  refine abs_mean univ_nonempty fun p _ => ?_
  rw [← expect_mul,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((a p).trans (by norm_num))).trans (q p)

theorem value_le (a : Free x y c σ T U) (q : Approx K g δ) :
    U.value σ T g ≤ (smooth K U).value σ T g + δ := by
  rw [value_eq,value_eq]
  linarith only [(abs_le.mp (gain_near a.base q)).1,h.energy_le a.ok]

end Kernel
end
end DiamondDimerizationEntropy.Mesh
