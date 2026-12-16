module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshPrice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSeal

/-! Variational values with a zero normal trace at the top. The
Lipschitz estimate also applies to tests with jumps. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {U : Flow G}
  {σ : ℕ → Bool} {T : ℕ} {g f : G → ℝ} {u M : ℝ}

def scores (x y : G) (σ : ℕ → Bool) (T : ℕ) (g : G → ℝ) :=
  {z : ℝ | ∃ V, Sealed x y 1 σ T V ∧ z = V.value σ T g}

def price (x y : G) (σ : ℕ → Bool) (T : ℕ) (g : G → ℝ) :=
  sSup (scores x y σ T g)

theorem zero_score : 0 ∈ scores x y σ T g :=
  ⟨_,blank_sealed _ _ _ _ _,(blank_value _ _ _).symm⟩

theorem Free.value_bound {c : ℝ} (a : Free x y c σ T U) (hg : ∀ p, |g p| ≤ M) :
    U.value σ T g ≤ M :=
  (sub_le_self _ a.ok.energy_nonneg).trans ((le_abs_self _).trans (gain_bound hg a.base))

theorem scores_bdd : BddAbove (scores x y σ T g) := by
  obtain ⟨M,b⟩ := (Set.finite_range (fun p => |g p|)).bddAbove
  refine ⟨M,?_⟩
  rintro _ ⟨V,a,rfl⟩
  exact a.toFree.value_bound fun p => b ⟨p,rfl⟩

theorem price_nonneg : 0 ≤ price x y σ T g := le_csSup scores_bdd zero_score

theorem Sealed.le_price (a : Sealed x y 1 σ T U) (g : G → ℝ) :
    U.value σ T g ≤ price x y σ T g := le_csSup scores_bdd ⟨U,a,rfl⟩

theorem price_le (h : ∀ V, Sealed x y 1 σ T V → V.value σ T g ≤ u) :
    price x y σ T g ≤ u := by
  refine csSup_le ⟨0,zero_score⟩ ?_
  rintro _ ⟨V,a,rfl⟩
  exact h V a

theorem near_price (x y : G) (σ : ℕ → Bool) (T : ℕ) (g : G → ℝ) (hu : 0 < u) :
    ∃ U, Sealed x y 1 σ T U ∧ price x y σ T g ≤ U.value σ T g + u := by
  by_contra! h
  have l : price x y σ T g ≤ price x y σ T g - u :=
    price_le fun V a => le_sub_iff_add_le.mpr (h V a).le
  linarith

theorem Free.value_lip {c : ℝ} (a : Free x y c σ T U) (g f : G → ℝ) :
    |U.value σ T g - U.value σ T f| ≤ 𝔼 p, |g p - f p| := by
  rw [value_eq,value_eq,sub_sub_sub_cancel_right,gain,gain,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_expect fun p _ => ?_)
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((a.base p).trans (by norm_num))

theorem price_lip (x y : G) (σ : ℕ → Bool) (T : ℕ) (g f : G → ℝ) :
    |price x y σ T g - price x y σ T f| ≤ 𝔼 p, |g p - f p| := by
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨price_le fun V a => (sub_le_iff_le_add'.mp
    (abs_le.mp (a.toFree.value_lip g f)).2).trans (add_le_add_left (a.le_price f) _),
    price_le fun V a => (sub_le_iff_le_add'.mp
      (abs_sub_le_iff.mp (a.toFree.value_lip g f)).2).trans (add_le_add_left (a.le_price g) _)⟩

end
end DiamondDimerizationEntropy.Mesh
