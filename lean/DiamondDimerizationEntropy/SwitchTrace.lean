module

public import DiamondDimerizationEntropy.MeshSwitchPenalty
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

/-- Only the two indicated sequences are compared. -/
def SamePrice (N : ℕ) (x y : G) (σ τ : ℕ → Bool) (T : ℕ) (C η : ℝ) :=
  ∀ {f}, Budget N x y C f → |optimum N x y σ T f - optimum N x y τ T f| ≤ η

theorem SamePrice.symm (a : SamePrice N x y σ τ T C η) : SamePrice N x y τ σ T C η :=
  fun h => (abs_sub_comm _ _).trans_le (a h)

theorem SamePrice.transfer [NeZero N] {q : Penalty G} (a : SamePrice N x y σ τ T C η)
    (w : Wins N x y σ T f q.cost U)
    (b : Budget N x y C (f-q.grad (U.b 0))) (v : Sealed x y 1 τ T V) :
    net N V τ T f - q.cost (V.b 0) ≤ net N U σ T f - q.cost (U.b 0) + η := by
  have e := (abs_sub_le_iff.mp (a b)).2
  rw [w.realize] at e
  have le := (v.le_optimum N _).trans (sub_le_iff_le_add'.mp e)
  rw [net_adjust,net_adjust] at le
  have m := q.minor (U.b 0) (V.b 0)
  rw [dot_sub] at m
  linarith only [le,m]

theorem Kernel.lift_squared (a : Kernel x y β K) (bound : ∀ p, K p ≤ M)
    (hr : 0 < r) (cost : M*(𝔼 p, (f p)^2) ≤ r^2) (z : G) :
    |blur K f z| ≤ r := by
  have b := (abs_expect_le univ fun p => K (z-p)*f p)
  have e : 2*r * (𝔼 p, |K (z-p)*f p|) ≤ 𝔼 p, (K (z-p)*r^2+M*(f p)^2) := by
    rw [mul_expect]
    refine expect_le_expect fun p _ => ?_
    have k := a.pos (z-p)
    rw [abs_mul,abs_of_nonneg k]
    linarith only [mul_nonneg k (sq_nonneg (r-|f p|)),
      mul_le_mul_of_nonneg_left (sq_abs (f p)).le k,
      mul_le_mul_of_nonneg_right (bound (z-p)) (sq_nonneg (f p))]
  rw [expect_add_distrib,← expect_mul,a.left,one_mul,← mul_expect] at e
  refine b.trans (le_of_mul_le_mul_left ?_ hr)
  linarith only [e,cost]

theorem double_trace {u v : G → ℝ} (a : Kernel x y β K) (bound : ∀ p, K p ≤ M)
    (hr : 0 < r) (hh : 0 < h) (hm : 0 ≤ M)
    (cost : (fitBlur K v h hh.le).cost u ≤ C) (pays : M*C ≤ h*r^2) (z : G) :
    |blur K (blur K u) z - blur K (blur K v) z| ≤ r := by
  rw [← Pi.sub_apply,← blur_sub]
  apply a.lift_squared bound hr
  apply le_of_mul_le_mul_left _ hh
  rw [mul_left_comm h M]
  exact (mul_le_mul_of_nonneg_left cost hm).trans pays

theorem double_energy (a : Kernel x y β K) (ok : Free x y 1 σ T U) :
    energy (smooth K (smooth K U)) σ T ≤ energy U σ T :=
  (a.energy_le (a.free ok).ok).trans (a.energy_le ok.ok)

omit [AddCommGroup G] in
@[simp] theorem net_zero (N T : ℕ) (σ : ℕ → Bool) (U : Flow G) :
    net N U σ T 0 = -(energy U σ T / N) := by simp [net,gain]

theorem replace_tail [NeZero N] (a : Kernel x y β K) (bound : ∀ p, K p ≤ M)
    (size : N*β ≤ M) (hm : 1 ≤ M) (hr : 0 < r) (hh : 0 < h)
    (pays : M*(C+η) ≤ h*r^2)
    (eq : SamePrice N x y σ τ T (M*(4*h)) η)
    (v : Sealed x y 1 τ T V) (cheap : energy V τ T / N ≤ C) :
    ∃ W, Sealed x y 1 σ T W ∧ energy W σ T / N ≤ energy V τ T / N + η ∧
      ∀ p, |W.b 0 p - blur K (blur K (V.b 0)) p| ≤ r := by
  let q := fitBlur K (V.b 0) h hh.le
  obtain ⟨U,w⟩ := maximize N x y σ T 0 q.cont
  have c := eq.transfer (q:=q) w (a.fit_budget w.1.base v.base size hm hh.le) v
  have zero : q.cost (V.b 0) = 0 := by simp [q,fitBlur]
  rw [zero,net_zero,net_zero] at c
  have pos : 0 ≤ q.cost (U.b 0) :=
    mul_nonneg hh.le (expect_nonneg fun _ _ => sq_nonneg _)
  have n := div_nonneg w.1.ok.energy_nonneg (res_pos N).le
  refine ⟨_,a.sealed (a.sealed w.1),?_,?_⟩
  · refine (div_le_div_of_nonneg_right (double_energy a w.1.toFree) (res_pos N).le).trans ?_
    linarith only [c,pos]
  exact double_trace a bound hr hh (zero_le_one.trans hm)
    (by change q.cost (U.b 0) ≤ _; linarith only [cheap,n,c]) pays

end
end DiamondDimerizationEntropy.Mesh
