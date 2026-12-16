module

public import DiamondDimerizationEntropy.MeshSupport
@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (bulkP)
open DiamondDimerizationEntropy.Blocks (axis)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {U V : Flow G} {T N t : ℕ} {K f b g : G → ℝ} {σ τ : ℕ → Bool}
  {β r ε δ M C h D η : ℝ}

/-- Two applications of a short convolution will be used on either
side of a seam. The squared error after the first is a smooth penalty. -/
def pull (K f : G → ℝ) (p : G) := 𝔼 z, K (z-p)*f z

theorem dot_pull (K f b : G → ℝ) : dot (pull K f) b = dot f (blur K b) := by
  simp only [dot,pull,blur,expect_mul,mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => by ring

theorem blur_chord (K : G → ℝ) (r : ℝ) (u v : G → ℝ) :
    blur K (chord r u v) = chord r (blur K u) (blur K v) := by
  funext p
  simp only [blur,chord,mul_add,expect_add_distrib,mul_expect]
  exact congrArg₂ (· + ·) (expect_congr rfl fun i _ => mul_left_comm _ _ _)
    (expect_congr rfl fun i _ => mul_left_comm _ _ _)

theorem blur_sub (K u v : G → ℝ) : blur K (u-v) = blur K u - blur K v := by
  funext p
  simp only [blur,Pi.sub_apply,mul_sub,expect_sub_distrib]

def fitBlur (K b : G → ℝ) (h : ℝ) (hh : 0 ≤ h) : Penalty G where
  cost u := h * 𝔼 p, (blur K u p - blur K b p)^2
  grad u := pull K fun p => 2*h*(blur K u p - blur K b p)
  cont := by
    simp only [blur,expect_eq_sum_div_card]
    fun_prop
  quad u v := by
    refine ⟨h * 𝔼 p, (blur K v p - blur K u p)^2,
      mul_nonneg hh (expect_nonneg fun _ _ => sq_nonneg _),fun r => ?_⟩
    rw [blur_chord,dot_pull,blur_sub]
    simp only [dot,chord,Pi.sub_apply,mul_expect,← expect_add_distrib]
    exact expect_congr rfl fun p _ => by ring

theorem Kernel.blur_bound (a : Kernel x y β K) (hf : ∀ z, |f z| ≤ 1) (p : G) :
    |blur K f p| ≤ 1 := by
  refine (abs_expect_le _ _).trans ?_
  simp only [abs_mul,abs_of_nonneg (a.pos _)]
  exact (a.weights p).scalar fun z _ => hf z

theorem Kernel.pull_budget (a : Kernel x y β K) (hf : ∀ z, |f z| ≤ h)
    (b : N*β ≤ M) (hm : 1 ≤ M) : Budget N x y (M*h) (pull K f) := by
  have hh := (abs_nonneg _).trans (hf 0)
  have q (p : G) : |pull K f p| ≤ h := by
    refine (abs_expect_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (a.pos _)]
    exact (expect_le_expect fun z _ => mul_le_mul_of_nonneg_left (hf z)
      (a.pos (z-p))).trans_eq (by rw [← expect_mul,a.right,one_mul])
  refine ⟨fun p => (q p).trans (le_mul_of_one_le_left hh hm),?_⟩
  intro v hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b hh)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine expect_le univ_nonempty fun p _ => ?_
  change |pull K f (p+v) - pull K f p| ≤ _
  rw [pull,pull,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun z _ => ?_)
  rw [← sub_mul,abs_mul,← sub_sub]
  have l : Grad x y β K := a.lip
  exact mul_le_mul (l.back _ _ hv) (hf z) (abs_nonneg _) l.nonneg

theorem Kernel.fit_budget (a : Kernel x y β K) (hf : ∀ z, |f z| ≤ 1) (hb : ∀ z, |b z| ≤ 1)
    (size : N*β ≤ M) (hm : 1 ≤ M) (hh : 0 ≤ h) :
    Budget N x y (M*(4*h)) ((0:G → ℝ) - (fitBlur K b h hh).grad f) := by
  let w := fun p => 2*h*(blur K f p-blur K b p)
  have l (p : G) : |w p| ≤ 4*h := by
    unfold w
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*h)]
    have u := (abs_sub _ _).trans (add_le_add (a.blur_bound hf p) (a.blur_bound hb p))
    linarith only [mul_le_mul_of_nonneg_left u hh]
  have u := (a.pull_budget l size hm).scale (-1)
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,zero_sub,Pi.neg_def,fitBlur,w] using u

end
end DiamondDimerizationEntropy.Mesh
