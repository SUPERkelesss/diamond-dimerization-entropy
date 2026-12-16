module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshAverage.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshTranslate

/-! Translation averages over an arbitrary finite index set keep the
constraints and contract the cost on each individual layer. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G I : Type} [AddCommGroup G] {x y : G} {T N : ℕ} {σ : ℕ → Bool}
  {s : Finset I} {U : Flow G}

def pool (s : Finset I) (A : I → Flow G) : Flow G where
  b k p := 𝔼 i ∈ s, (A i).b k p
  j k p := 𝔼 i ∈ s, (A i).j k p
  q k p := 𝔼 i ∈ s, (A i).q k p

omit [AddCommGroup G] in
theorem pool_row (ne : s.Nonempty) (A : I → Flow G) (σ : ℕ → Bool) (k : ℕ) (p : G) :
    (pool s A).row σ k p = 𝔼 i ∈ s, (A i).row σ k p :=
  marks_avg ne _ _ _ _

theorem pool_ok (ne : s.Nonempty) {A : I → Flow G}
    (h : ∀ i ∈ s, Sealed x y 1 σ T (A i)) : Sealed x y 1 σ T (pool s A) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro k hk p
    simp only [pool,diff,one_mul,← expect_sub_distrib,← expect_add_distrib]
    exact expect_congr rfl fun i hi => by simpa only [diff,one_mul] using (h i hi).div k hk p
  · intro k hk p
    rw [pool_row ne]
    exact mean_mem ne fun i hi => (h i hi).ok k hk p
  · intro p
    exact (abs_expect_le _ _).trans (expect_le ne fun i hi => (h i hi).base p)
  intro p
  exact (expect_congr rfl (fun i hi => (h i hi).top p)).trans (expect_const ne 0)

def moving (s : Finset I) (z : I → G) (U : Flow G) :=
  pool s (fun i => moveFlow (z i) U)

theorem Sealed.moving (h : Sealed x y 1 σ T U) (ne : s.Nonempty) (z : I → G) :
    Sealed x y 1 σ T (Mesh.moving s z U) :=
  pool_ok ne fun _ _ => h.move _

variable [Fintype G]

theorem moving_cost (h : U.Admits σ T) (ne : s.Nonempty) (z : I → G)
    {k : ℕ} (hk : k < T) :
    (𝔼 p, charge ((moving s z U).row σ k p)) ≤ (𝔼 p, charge (U.row σ k p)) := by
  unfold moving
  simp_rw [pool_row ne]
  refine (expect_le_expect fun p _ => jensen ne (a := fun i =>
    (moveFlow (z i) U).row σ k p) (fun i _ => h k hk (p+z i))).trans_eq ?_
  rw [expect_comm]
  exact (expect_congr rfl fun i _ => slide_mean (z i) (fun p => charge (U.row σ k p))).trans
    (expect_const ne _)

theorem moving_energy (h : U.Admits σ T) (ne : s.Nonempty) (z : I → G) :
    energy (moving s z U) σ T ≤ energy U σ T :=
  sum_le_sum fun _ hk => moving_cost h ne z (mem_range.mp hk)

theorem dot_slide (x : G) (f b : G → ℝ) : dot f (slide x b) = dot (slide (-x) f) b := by
  symm
  rw [dot,← slide_mean x]
  simp [dot,slide]

theorem moving_gain (s : Finset I) (z : I → G) (U : Flow G) (f : G → ℝ) :
    gain (moving s z U) f = 𝔼 i ∈ s, dot (slide (-z i) f) (U.b 0) := by
  simp only [gain,moving,pool,moveFlow,mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun i _ => dot_slide (z i) f (U.b 0)

end
end DiamondDimerizationEntropy.Mesh
