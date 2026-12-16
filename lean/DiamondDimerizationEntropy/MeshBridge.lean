module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshBridge.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshJoin
public import DiamondDimerizationEntropy.MeshPrimitive

/-! A mean-zero normal trace of small amplitude can be returned
to zero in one long period with arbitrarily small cost per layer,
uniformly in the sign sequence. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {L N : ℕ} [NeZero L] [NeZero N] {δ : ℝ}

def fade (m : ℕ) (f j q : Space L N → ℝ) : Flow (Space L N) where
  b k p := (1-k/(m:ℝ))*f p
  j _ := j
  q _ := q

theorem bridge (L : ℕ) [NeZero L] (hd : 0 < δ) :
    ∃ u > 0, ∀ {N : ℕ} [NeZero N] (σ : ℕ → Bool) (f : Space L N → ℝ),
      (∀ p, |f p| ≤ u) → (𝔼 p, f p) = 0 →
      ∃ V : Flow (Space L N), Sealed (X L N) (Y L N) 1 σ (L*N) V ∧
        (∀ p, V.b 0 p = f p) ∧ energy V σ (L*N) ≤ ↑(L*N)*δ := by
  obtain ⟨u,hu,fine⟩ := small_cost hd
  refine ⟨u,hu,?_⟩
  intro N inst σ f hf h
  obtain ⟨j,q,hj,hq,e⟩ := primitive hf h
  let V := fade (L*N) f j q
  have m : (0:ℝ) < ↑(L*N) := Nat.cast_pos.mpr (NeZero.pos (L*N))
  have b (k) (hk : k ≤ L*N) (p) : |V.b k p| ≤ u := by
    have l : (k:ℝ)/↑(L*N) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) m.le
    simp only [V,fade,abs_mul,abs_of_nonneg (sub_nonneg.mpr l)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (by positivity))).trans (hf p)
  have ok (k) (hk : k < L*N) (p) := fine (σ k) _ _ _ (b (k+1) hk p) (hj p) (hq p)
  refine ⟨V,⟨⟨?_,fun k hk p => (ok k hk p).1,?_⟩,?_⟩,?_,?_⟩
  · intro k _ p
    simp only [V,fade,e,Nat.cast_add,Nat.cast_one]
    ring
  · intro p
    exact (marks_bounds (fine true _ _ _ (b 0 (Nat.zero_le _) p) (hj p) (hq p)).1).1
  · intro p
    simp only [V,fade,div_self m.ne',sub_self,zero_mul]
  · intro p
    simp [V,fade]
  refine (sum_le_sum (s := range (L*N)) (g := fun _ => δ)
    fun k hk => expect_le univ_nonempty fun p _ => (ok k (mem_range.mp hk) p).2).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]

end
end DiamondDimerizationEntropy.Mesh
