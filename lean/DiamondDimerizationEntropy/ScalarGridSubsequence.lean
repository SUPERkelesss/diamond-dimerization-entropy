module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridSubsequence.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridHeight
public import DiamondDimerizationEntropy.ScalarGridJensen

/-! Take a subsequence with exact divisibility at each resolution and a height error smaller than the coarse cell size on every fixed box. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {K l t : ℕ → ℕ} [∀ n, NeZero (K n)] [∀ n, NeZero (l n)]
  {a b s : ℝ} {U : P → ℝ} {V : ℕ → P → ℝ} {L : P → ℝ}
variable {N : ℕ → ℕ} [∀ n, NeZero (N n)] {B : ℝ} {β : ℕ → ℝ}

theorem pointwise (h : TendstoLocallyUniformly V U atTop) (p : P) :
    Tendsto (fun n => V n p) atTop (𝓝 (U p)) :=
  h.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ p)

theorem compact (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ∀ n, Lip a b (V n))
    (p : ∀ n, Period 1 (β n) (V n)) (z : ∀ n, V n 0 = 0)
    (b0 : Tendsto β atTop (𝓝 B)) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∃ U, Lip a b U ∧ Period 1 B U ∧ U 0 = 0 ∧
      TendstoLocallyUniformly (V ∘ j) U atTop := by
  obtain ⟨j,h,U,_,w⟩ := HeightCompact.extract (H := V)
    (fun n => (v n).lipschitz ha hb) (M := 0) (fun n => by rw [z,abs_zero])
  refine ⟨j,h.tendsto_atTop,U,Lip.limit (fun n => v (j n)) (pointwise w),?_,?_,w⟩
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (pointwise w (x+1,y))
      ((pointwise w (x,y)).add (b0.comp h.tendsto_atTop)) (.of_forall fun n => p (j n) x y)
  exact tendsto_nhds_unique_of_eventuallyEq (pointwise w 0) tendsto_const_nhds
    (.of_forall fun n => z (j n))

theorem Close.mono {K : ℕ} {V : P → ℝ} {r : ℝ} (h : Close K s V U) (l : r ≤ s) :
    Close K r V U := fun p hp => h p ⟨hp.1,hp.2.1,hp.2.2.trans l⟩

theorem uniform_on (h : TendstoLocallyUniformly V U atTop) (s : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ closed s, |V n p-U p| ≤ ε := by
  have w := tendstoLocallyUniformly_iff_forall_isCompact.mp h _ (compact_closed s)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp w ε e] with n hn
  intro p hp
  rw [← Real.dist_eq,dist_comm]
  exact (hn p hp).le

theorem select (h : TendstoLocallyUniformly V U atTop)
    (div : ∀ n, ∀ᶠ j in atTop, K n ∣ N j) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∃ l : ℕ → ℕ, (∀ n, NeZero (l n)) ∧
      (∀ n, N (j n) = K n * l n) ∧ ∀ s : ℝ, ∀ᶠ n in atTop, Close (K n) s (V (j n)) U := by
  have step (n : ℕ) : ∃ j l, n ≤ j ∧ NeZero l ∧ N j = K n * l ∧
      Close (K n) n (V j) U := by
    obtain ⟨j,⟨nj,l,e⟩,w⟩ := (((eventually_ge_atTop n).and (div n)).and
      (uniform_on h n (show 0 < 1/(K n:ℝ)^2 by have := res_pos (K n); positivity))).exists
    refine ⟨j,l,nj,⟨?_⟩,e,w⟩
    intro z
    exact NeZero.ne (N j) (by rw [e,z,mul_zero])
  choose j l le nz eq d using step
  refine ⟨j,tendsto_atTop_mono le tendsto_id,l,nz,eq,?_⟩
  intro s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with n hn
  exact (d n).mono hn

end
end DiamondDimerizationEntropy.ScalarGrid
