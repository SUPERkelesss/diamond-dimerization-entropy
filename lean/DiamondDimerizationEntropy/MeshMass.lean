module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshMass.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshCenter

/-! Horizontal mass is conserved. A bounded energy budget supplies
a slice of small mean absolute current at a uniformly bounded depth,
and controls the conserved mean even for a free top. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {U : Flow G} {x y : G} {c u C : ℝ}
  {σ : ℕ → Bool} {T t : ℕ}

theorem diff_mean (x : G) (f : G → ℝ) : (𝔼 p, diff x f p) = 0 := by
  have e : (𝔼 z, f (z-x)) = 𝔼 z, f z :=
    Fintype.expect_equiv (Equiv.subRight x) _ _ (fun z => rfl)
  simp only [diff,expect_sub_distrib,e,sub_self]

theorem Flow.Div.mass (h : U.Div x y c T) (ht : t ≤ T) :
    (𝔼 p, U.b t p) = 𝔼 p, U.b 0 p := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [← ih (by omega)]
    simp only [h k ht,expect_add_distrib,← mul_expect,diff_mean,mul_zero,add_zero]

theorem Sealed.mass (a : Sealed x y c σ T U) (ht : t ≤ T) : (𝔼 p, U.b t p) = 0 := by
  rw [a.div.mass ht,← a.div.mass le_rfl]
  simp [a.top]

omit [Fintype G] in
theorem Free.cut (a : Free x y c σ T U) (ht : t ≤ T) : Free x y c σ t U :=
  ⟨fun k hk => a.div k (hk.trans_le ht),fun k hk => a.ok k (hk.trans_le ht),a.base⟩

omit [AddCommGroup G] in
theorem Flow.Admits.energy_mono (a : U.Admits σ T) (ht : t ≤ T) :
    energy U σ t ≤ energy U σ T :=
  sum_le_sum_of_subset_of_nonneg (range_mono ht) fun k hk _ =>
    expect_nonneg fun p _ => (charge_bounds (a k (mem_range.mp hk) p)).1

omit [AddCommGroup G] in
theorem Flow.Admits.energy_controls_mass (a : U.Admits σ T) {η D : ℝ}
    (d : ∀ v ∈ domain, |B v| ≤ η+D*charge v) [Nonempty G] :
    (∑ k ∈ range T, 𝔼 p, |U.b (k+1) p|) ≤ T*η+D*energy U σ T := by
  have b (k) (h : k ∈ range T) :
      (𝔼 p, |U.b (k+1) p|) ≤ η+D*(𝔼 p, charge (U.row σ k p)) := by
    rw [mul_expect,← Fintype.expect_const (ι := G) η,← expect_add_distrib]
    refine expect_le_expect fun p _ => ?_
    have e : B (U.row σ k p) = U.b (k+1) p := by simp [B,row,marks]
    rw [← e]
    exact d _ (a k (mem_range.mp h) p)
  simpa only [energy,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum]
    using sum_le_sum b

theorem find_slice (hc : 0 ≤ C) (hu : 0 < u) :
    ∃ K : ℕ, 0 < K ∧ ∀ {N T : ℕ} [NeZero N] {G : Type} [AddCommGroup G] [Fintype G]
      {σ : ℕ → Bool} {U : Flow G}, K*N ≤ T → U.Admits σ T → energy U σ T ≤ N*C →
      ∃ t ≤ K*N, (𝔼 p, |U.b t p|) ≤ u := by
  obtain ⟨D,hd,d⟩ := small_energy (half_pos hu)
  obtain ⟨K,hk⟩ := exists_nat_gt (D*C/(u/2))
  have a : 0 < K := by exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ D*C/(u/2)) hk)
  refine ⟨K,a,?_⟩
  intro N T inst G ag ft σ U ht ok e
  by_contra! h
  have b := sum_le_sum (s := range (K*N))
    (fun k hmem => (h (k+1) (mem_range.mp hmem)).le)
  rw [sum_const,card_range,nsmul_eq_mul] at b
  have f : U.Admits σ (K*N) := fun k z => ok k (z.trans_le ht)
  have t := b.trans (f.energy_controls_mass d)
  rw [Nat.cast_mul] at t
  linarith only [t,mul_le_mul_of_nonneg_left ((ok.energy_mono ht).trans e) hd.le,
    mul_lt_mul_of_pos_right ((div_lt_iff₀ (half_pos hu)).mp hk) (Nat.cast_pos.mpr
      (NeZero.pos N) : (0:ℝ) < N)]

theorem small_mass (hc : 0 ≤ C) (hu : 0 < u) :
    ∃ K : ℕ, 0 < K ∧ ∀ {N T : ℕ} [NeZero N] {G : Type} [AddCommGroup G] [Fintype G]
      {x y : G} {c : ℝ} {σ : ℕ → Bool} {U : Flow G}, K*N ≤ T → Free x y c σ T U →
      energy U σ T ≤ N*C → |𝔼 p, U.b 0 p| ≤ u := by
  obtain ⟨K,hk,f⟩ := find_slice hc hu
  refine ⟨K,hk,?_⟩
  intro N T inst G ag ft x y c σ U ht a e
  obtain ⟨t,lt,v⟩ := f ht a.ok e
  rw [← a.div.mass (lt.trans ht)]
  exact (abs_expect_le _ _).trans v

end
end DiamondDimerizationEntropy.Mesh
