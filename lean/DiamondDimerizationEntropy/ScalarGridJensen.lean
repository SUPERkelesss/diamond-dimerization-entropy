module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridJensen.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridIntegral

/-! Convex lower bounds survive rectangular averaging with exact normalization. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {K l t i k : ℕ} [NeZero K] [NeZero l] {a b s ε : ℝ} {U V : P → ℝ} {p : P}
variable {L : P → ℝ}

theorem convex_mean {ι : Type} {r : Finset ι} (nr : r.Nonempty)
    (c : ConvexOn ℝ (AngularDomination.rect a b) L)
    {f : ι → P} (h : ∀ i ∈ r, f i ∈ AngularDomination.rect a b) :
    (𝔼 i ∈ r, (f i).1, 𝔼 i ∈ r, (f i).2) ∈ AngularDomination.rect a b ∧
    L (𝔼 i ∈ r, (f i).1, 𝔼 i ∈ r, (f i).2) ≤ 𝔼 i ∈ r, L (f i) := by
  have hr : (r.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nr.card_pos.ne'
  have e (g : ι → ℝ) :
      (𝔼 i ∈ r, g i) = ∑ i ∈ r, (r.card:ℝ)⁻¹ • g i := by
    simp only [expect_eq_sum_div_card,smul_eq_mul,← mul_sum,div_eq_inv_mul]
  have p : (𝔼 i ∈ r, (f i).1, 𝔼 i ∈ r, (f i).2) =
      ∑ i ∈ r, (r.card:ℝ)⁻¹ • f i := by
    ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,e]
  have w : ∑ _i ∈ r, (r.card:ℝ)⁻¹ = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hr]
  rw [p,e]
  exact ⟨c.1.sum_mem (fun _ _ => by positivity) w h,c.map_sum_le (fun _ _ => by positivity) w h⟩

theorem pair_le (c : ConvexOn ℝ (AngularDomination.rect a b) L)
    {f : ℕ → ℕ → P} (h : ∀ i k, f i k ∈ AngularDomination.rect a b) (i k : ℕ) :
    L (pair l f i k) ≤ coarse l (fun i k => L (f i k)) i k := by
  have ne := nonempty_range_iff.mpr (NeZero.ne l)
  have e (u : ℕ) := convex_mean ne c (fun v _ => h (i*l+u) (k*l+v))
  exact (convex_mean ne c (fun u _ => (e u).1)).2.trans (expect_le_expect fun u _ => (e u).2)

omit [NeZero K] in
theorem total_mono {f g : ℕ → ℕ → ℝ} (h : ∀ i < K, ∀ k < t, f i k ≤ g i k) :
    total K t f ≤ total K t g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ hk => expect_le_expect fun _ hi =>
    h _ (mem_range.mp hi) _ (mem_range.mp hk)) (Nat.cast_nonneg _)

omit [NeZero K] in
theorem total_eq {f g : ℕ → ℕ → ℝ} (h : ∀ i < K, ∀ k < t, f i k = g i k) :
    total K t f = total K t g :=
  congrArg (·/(K:ℝ)) (sum_congr rfl fun _ hk => expect_congr rfl fun _ hi =>
    h _ (mem_range.mp hi) _ (mem_range.mp hk))

theorem avg_le (c : ConvexOn ℝ (AngularDomination.rect a b) L) (v : Lip a b V) :
    action K t L (avg K l V) ≤ price (K*l) (t*l) L V := by
  unfold price action
  rw [← grouped K t l]
  exact total_mono (fun i _ k _ => pair_le c (stencil_mem v) i k)

end
end DiamondDimerizationEntropy.ScalarGrid
