module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastResponse.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastFlip

/-! A negative stack near its reflected trial gives a one-sided bound for the signed transverse current observed only in the reflected slab. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}
open DiamondBackground (rho)

theorem observed_bound (v : Scalar σ t B V) (hk : k < t) (b : |B| ≤ 1/4) :
    |observed V k B| ≤ 1 := by
  have z : |(𝔼 x, V.q k x)| ≤ 3/4 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => by
      have p := (v.free.ok k hk x).1 0
      cases e : σ k <;> simp [Flow.row,marks,e] at p <;> rw [abs_le] <;> constructor <;> linarith)
  rw [observed,abs_le]
  constructor <;> linarith only [abs_le.mp z,abs_le.mp b]

theorem response_bound (v : Scalar σ t B V) (h : m ≤ t) (b : |B| ≤ 1/4) :
    |response V m B| ≤ (m:ℝ)/N := by
  rw [response,abs_div,abs_of_pos (res_pos N)]
  apply div_le_div_of_nonneg_right _ (res_pos N).le
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun _ hk =>
    observed_bound v ((mem_range.mp hk).trans_le h) b)).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,mul_one]

theorem background_change (b : |B| ≤ 1/4) (p : 0 ≤ g) (l : m ≤ N) :
    m*(DiamondBackground.m B (-g)-DiamondBackground.m B g)/N ≤ g*|rho B g| := by
  have y := DiamondBackground.gain (in_J b) g
  have h := DiamondBackground.m_le_zero_force (in_J b) (-g)
  have e : DiamondBackground.m B (-g)-DiamondBackground.m B g ≤ g*|rho B g| := by
    linarith only [y,h,mul_le_mul_of_nonneg_left (le_abs_self (rho B g)) p]
  rw [div_le_iff₀ (res_pos N),mul_comm (g*_)]
  exact (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by positivity))

theorem flip_bound (v : Scalar (down m) t B V) (hb : Interior B g h)
    (p : 0 ≤ g) (l : m ≤ N) (y : m ≤ t) (q : Penalty (ZMod N)) :
    score q (rectify (down m) V) up t B g ≤ score q V (down m) t B g + 3*g := by
  have z := (response_bound (rectified v) y hb.bound).trans
    (div_le_one_of_le₀ (Nat.cast_le.mpr l) (res_pos N).le)
  have o : |rho B g| ≤ 1 := (show |rho B g| < 1/20 from hb.rho true).le.trans (by norm_num)
  linarith only [flip v y g q,background_change hb.bound p l,
    mul_le_mul_of_nonneg_left (abs_le.mp z).1 p,mul_le_mul_of_nonneg_left o p]

theorem sign_test (v : Scalar (down m) t B V) (b : |B| ≤ 1/4)
    (p : 0 < g) (l : m ≤ N) (y : m ≤ t)
    (near : score q V (down m) t B g ≤ score q (rectify (down m) V) up t B g + 3*g^2) :
    response (rectify (down m) V) m B ≤ (|rho B g|+3*g)/2 := by
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [near,flip v y g q,background_change b p.le l]

end
end DiamondDimerizationEntropy.Fast
