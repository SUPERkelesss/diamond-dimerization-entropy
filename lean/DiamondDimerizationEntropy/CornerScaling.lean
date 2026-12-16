module

/- Adapted from ice-residual-entropy/lean/IceEntropy/CornerScaling.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Factorial blow-up for the dimer sawtooth. Horizontal coordinates have either sign.
Divisibility comparison is an input from the minimization problem. -/

@[expose] public section
namespace DiamondDimerizationEntropy.CornerScaling
open Filter Topology Set
noncomputable section

abbrev Height := ℝ → ℝ → ℝ

def dilation (H : Height) (n : ℕ) (x z : ℝ) : ℝ :=
  n * H (x/n) (z/n)

def Decreasing (H : Height) : Prop :=
  ∀ x z, 0 ≤ z → ∀ m n : ℕ, 0 < m → 0 < n → m ∣ n →
    dilation H n x z ≤ dilation H m x z

def Converges (H U : Height) : Prop :=
  ∀ x z, 0 ≤ z → Tendsto (fun n => dilation H (Nat.factorial n) x z) atTop (𝓝 (U x z))

def RayContinuous (U : Height) : Prop :=
  ∀ x z, 0 ≤ z → ContinuousOn (fun a => U (a*x) (a*z)) (Ioi 0)

variable {H U : Height}

theorem below (hd : Decreasing H) (hc : Converges H U)
    (x z : ℝ) (hz : 0 ≤ z) (m : ℕ) (hm : 0 < m) : U x z ≤ dilation H m x z := by
  apply le_of_tendsto (hc x z hz)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact hd x z hz m _ hm (Nat.factorial_pos n) (Nat.dvd_factorial hm hn)

theorem nat_scale (hd : Decreasing H) (hc : Converges H U)
    (x z : ℝ) (hz : 0 ≤ z) (k : ℕ) (hk : 0 < k) :
    U (k*x) (k*z) = k * U x z := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hz' := mul_nonneg hk'.le hz
  let F := fun n => dilation H (k * Nat.factorial n) (k*x) (k*z)
  have hf : Tendsto F atTop (𝓝 (U (k*x) (k*z))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc _ _ hz')
      (fun n => below hd hc _ _ hz' _ (Nat.mul_pos hk (Nat.factorial_pos n)))
      (fun n => hd _ _ hz' _ _ (Nat.factorial_pos n) (Nat.mul_pos hk (Nat.factorial_pos n))
        (dvd_mul_left _ _))
  refine tendsto_nhds_unique_of_forall hf ((hc x z hz).const_mul (k : ℝ)) ?_
  intro n
  dsimp [F,dilation]
  rw [Nat.cast_mul, mul_div_mul_left _ _ hk'.ne', mul_div_mul_left _ _ hk'.ne', mul_assoc]

theorem ratio_scale (hd : Decreasing H) (hc : Converges H U)
    (x z : ℝ) (hz : 0 ≤ z) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    U (m/(n : ℝ)*x) (m/(n : ℝ)*z) = m/(n : ℝ) * U x z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have cancel (y : ℝ) : (n : ℝ) * (m/(n : ℝ)*y) = m*y := by field_simp
  apply mul_left_cancel₀ hn'.ne'
  rw [← nat_scale hd hc _ _ (mul_nonneg (by positivity) hz) n hn,
    cancel, cancel, cancel, nat_scale hd hc x z hz m hm]

theorem homogeneous (hd : Decreasing H) (hc : Converges H U) (hr : RayContinuous U)
    (x z : ℝ) (hz : 0 ≤ z) (a : ℝ) (ha : 0 < a) :
    U (a*x) (a*z) = a * U x z := by
  let r := fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / n
  have ht : Tendsto r atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have cont := (hr x z hz).continuousAt (isOpen_Ioi.mem_nhds ha)
  refine tendsto_nhds_unique_of_eventuallyEq (cont.tendsto.comp ht) (ht.mul_const (U x z)) ?_
  filter_upwards [ht.eventually_const_lt ha, eventually_gt_atTop 0] with n hp hn
  have hm : 0 < ⌊a * (n : ℝ)⌋₊ := by
    by_contra! he
    simp [r,Nat.eq_zero_of_le_zero he] at hp
  exact ratio_scale hd hc x z hz _ n hm hn

def LocalCorner (H : Height) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| < δ →
    H x 0 = min x 0 ∧
    ∀ z, 0 ≤ z → z < δ → H x 0 - z ≤ H x z ∧ H x z ≤ H x 0

def limitHeight (H : Height) (x z : ℝ) : ℝ :=
  ⨅ n : ℕ, dilation H (Nat.factorial n) x z

theorem eventual_bounds (hb : LocalCorner H) (x z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ n : ℕ in atTop, min x 0 - z ≤ dilation H (Nat.factorial n) x z ∧
      dilation H (Nat.factorial n) x z ≤ min x 0 := by
  obtain ⟨δ,hδ,corner⟩ := hb
  have tx := (tendsto_const_div_atTop_nhds_zero_nat x).comp factorial_tendsto_atTop
  have tz := (tendsto_const_div_atTop_nhds_zero_nat z).comp factorial_tendsto_atTop
  filter_upwards [tx.abs.eventually_lt_const (by simpa using hδ : |(0 : ℝ)| < δ),
    tz.eventually_lt_const hδ] with n hx hzu
  let k : ℝ := Nat.factorial n
  have hk : 0 < k := by unfold k; exact_mod_cast Nat.factorial_pos n
  obtain ⟨he,hv⟩ := corner (x/k) hx
  obtain ⟨lo,hi⟩ := hv (z/k) (div_nonneg hz hk.le) hzu
  have eq : k * H (x/k) 0 = min x 0 := by
    rw [he, mul_min_of_nonneg _ _ hk.le, mul_zero, mul_div_cancel₀ _ hk.ne']
  have h₁ := mul_le_mul_of_nonneg_left lo hk.le
  have h₂ := mul_le_mul_of_nonneg_left hi hk.le
  rw [mul_sub, eq, mul_div_cancel₀ _ hk.ne'] at h₁
  rw [eq] at h₂
  exact ⟨h₁,h₂⟩

theorem convergence (hd : Decreasing H) (hb : LocalCorner H) :
    Converges H (limitHeight H) := by
  intro x z hz
  have anti : Antitone (fun n => dilation H (Nat.factorial n) x z) :=
    fun i j hij => hd x z hz _ _ (Nat.factorial_pos i) (Nat.factorial_pos j)
      (Nat.factorial_dvd_factorial hij)
  apply tendsto_atTop_ciInf anti
  refine ⟨min x 0 - z, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨n,hn,hi⟩ := ((eventual_bounds hb x z hz).and (eventually_ge_atTop i)).exists
  exact hn.1.trans (anti hi)

theorem limit_bounds (hc : Converges H U) (hb : LocalCorner H)
    (x z : ℝ) (hz : 0 ≤ z) :
    min x 0 - z ≤ U x z ∧ U x z ≤ min x 0 := by
  have h := eventual_bounds hb x z hz
  exact ⟨ge_of_tendsto (hc x z hz) (h.mono fun _ ht => ht.1),
    le_of_tendsto (hc x z hz) (h.mono fun _ ht => ht.2)⟩

end
end DiamondDimerizationEntropy.CornerScaling
