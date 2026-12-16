module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The endpoint response on the honeycomb face

The only input about the planar model is the supporting inequality at
the sine weights. The optimal triple may itself lie on the boundary.
No derivative of entropy on an edge is taken.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Honeycomb
open Real
noncomputable section

abbrev Entropy := ℝ → ℝ → ℝ → ℝ

def price (x : ℝ) := log (sin (π*x))

def SineSupport (S : Entropy) : Prop :=
  ∀ a b c u v w : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=1 →
    0 < u → 0 < v → 0 < w → u+v+w=1 →
    S a b c ≤ S u v w - ((a-u)*price u + (b-v)*price v + (c-w)*price w)

def BestAtDifference (S : Entropy) (a b c : ℝ) : Prop :=
  ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u+v+w=1 → v-w=b-c →
    S a b c ≤ S u v w → a=u

lemma product_bound (x y : ℝ) : sin (x+y) * sin (x-y) ≤ sin x * sin x := by
  rw [sin_add,sin_sub]
  have h : sin (x) * sin x - sin y * sin y =
      (sin x * cos y + cos x * sin y) * (sin x * cos y - cos x * sin y) := by
    linear_combination sin y ^ 2 * sin_sq_add_cos_sq x - sin x ^ 2 * sin_sq_add_cos_sq y
  rw [← h]
  exact sub_le_self _ (mul_self_nonneg _)

theorem price_bound {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hs : u+v+w=1) (he : v+w=2*u) : price v + price w ≤ 2*price u := by
  have hp {a : ℝ} (ha : 0 < a) (ha' : a < 1) : 0 < sin (π*a) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha) (by simpa using mul_lt_mul_of_pos_left ha' pi_pos)
  have h₁ := hp hu (by linarith)
  have h₂ := hp hv (by linarith)
  have h₃ := hp hw (by linarith)
  have h := product_bound (π*u) (π*(v-u))
  rw [show π*u+π*(v-u) = π*v by ring,
    show π*u-π*(v-u) = π*w by linear_combination -π * he] at h
  unfold price
  rw [two_mul,← log_mul h₂.ne' h₃.ne',← log_mul h₁.ne' h₁.ne']
  exact log_le_log (mul_pos h₂ h₃) h

theorem zero_response {S : Entropy} (hs : SineSupport S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=1)
    (hopt : BestAtDifference S a b c) : 0 ≤ 1/3 - a := by
  by_contra! hneg
  let u : ℝ := 1/3
  let t := (a-u)/2
  let v := b+t
  let w := c+t
  have hu : 0 < u := by unfold u; norm_num
  have ht : 0 < t := by unfold t u; linarith
  have hv : 0 < v := add_pos_of_nonneg_of_pos hb ht
  have hw : 0 < w := add_pos_of_nonneg_of_pos hc ht
  have sum : u+v+w=1 := by unfold v w t; linarith
  have eq : v+w=2*u := by unfold v w t u; linarith
  have hq := price_bound hu hv hw sum eq
  have hcost := hs a b c u v w ha hb hc h hu hv hw sum
  have aa : a-u = 2*t := by unfold t; ring
  have bb : b-v = -t := by unfold v; ring
  have cc : c-w = -t := by unfold w; ring
  rw [aa,bb,cc] at hcost
  have cmp : S a b c ≤ S u v w := by linarith [mul_le_mul_of_nonneg_left hq ht.le]
  have e := hopt u v w hu.le hv.le hw.le sum (by unfold v w; ring) cmp
  linarith

end
end DiamondDimerizationEntropy.Honeycomb
