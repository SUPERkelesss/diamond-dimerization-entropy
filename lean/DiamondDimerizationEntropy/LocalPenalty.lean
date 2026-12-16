module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalPenalty.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalExtract

/-! Quadratic penalties on the fast trace lift to the 3D surface by conditioning and weighting by the area. The gradient has no inverse area factor. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [Fintype G] [Nonempty G] {N : ℕ} [NeZero N]
  {D δ : ℝ} {u v : G → ℝ} {q : Penalty (ZMod N)}

def half (b : G → ℝ) := ∀ p, |b p| ≤ 1

structure Tame (q : Penalty (ZMod N)) (D : ℝ) : Prop where
  nn : 0 ≤ D
  cost : ∀ b, half b → 0 ≤ q.cost b ∧ q.cost b ≤ D
  grad : ∀ b, half b → Budget N 1 0 D (q.grad b)

omit [Nonempty G] in
theorem dot_gap (u v f : G → ℝ) (h : ∀ p, |f p| ≤ D) :
    |dot f (u-v)| ≤ D * gap u v := by
  rw [dot,gap,mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h p) (abs_nonneg _)

theorem Tame.compare (a : Tame q D) {u v : ZMod N → ℝ} (h : half u) (p : gap u v ≤ δ) :
    q.cost u ≤ q.cost v + D*δ := by
  have g := dot_gap v u _ (a.grad u h).size
  rw [gap_comm v] at g
  linarith only [a.nn,(abs_le.mp g).1,mul_le_mul_of_nonneg_left p a.nn,q.minor u v]

theorem Tame.close (a : Tame q D) {u v : ZMod N → ℝ} (h : half u) (p : ∀ x, |u x-v x| ≤ δ) :
    q.cost u ≤ q.cost v + D*δ :=
  a.compare h (expect_le univ_nonempty fun _ _ => p _)

variable {M : ℕ} [NeZero M] {w : ZMod M → ℝ}

omit [NeZero N] in
theorem tracks.across_bound (a : Region w) {b : Rect N M → ℝ} {v : ZMod N → ℝ}
    (h : tracks w b v δ) (x) : |across w b x-v x| ≤ δ := by
  have e := abs_expect_le (sites w) (fun y => b (x,y)-v x)
  rw [expect_sub_distrib,expect_const a.ne] at e
  apply (mul_le_mul_iff_right₀ a.pos).mp
  refine (mul_le_mul_of_nonneg_left e a.pos.le).trans ?_
  rw [a.weigh]
  exact h x

theorem across_dot (a : Region w) (f : ZMod N → ℝ) (b : Rect N M → ℝ) :
    area w * dot f (across w b) = dot (fun p => w p.2*f p.1) b := by
  rw [dot,dot,avg_rect,expect_comm,mul_expect]
  refine expect_congr rfl fun x _ => ?_
  rw [mul_left_comm,a.across,mul_expect]
  exact expect_congr rfl fun _ _ => by ring

omit [NeZero N] in
theorem across_cont (N : ℕ) (w : ZMod M → ℝ) :
    Continuous (across (N := N) w) := by
  apply continuous_pi
  intro x
  simp only [across,expect_eq_sum_div_card]
  fun_prop

omit [NeZero N] in
theorem across_chord (w : ZMod M → ℝ) (r : ℝ) (u v : Rect N M → ℝ) :
    across w (chord r u v) = chord r (across w u) (across w v) := by
  funext x
  simp only [across,chord,expect_add_distrib,← mul_expect]

def lift (a : Region w) (q : Penalty (ZMod N)) : Penalty (Rect N M) where
  cost b := area w * q.cost (across w b)
  grad b p := w p.2 * q.grad (across w b) p.1
  cont := continuous_const.mul (q.cont.comp (across_cont _ _))
  quad u v := by
    obtain ⟨d,hd,e⟩ := q.quad (across w u) (across w v)
    have h : across w (v-u) = across w v - across w u := by
      funext x
      simp only [across,Pi.sub_apply,expect_sub_distrib]
    refine ⟨area w*d,mul_nonneg a.pos.le hd,fun r => ?_⟩
    rw [across_chord,e,← h,← across_dot a]
    ring

end
end DiamondDimerizationEntropy.Localize
