module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshRules.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshMoment

/-! Comparison and submodularity in macroscopic units for every
test in a bounded variation class, including step data and prices
depending on averages of the trace. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

open ThermodynamicLimit
variable {G : Type} [AddCommGroup G] [Fintype G]
  {L H d N : ℕ} {C D η : ℝ}

open Blocks (axis)

/-- The two estimates needed for the slow and fast problems share
one reference potential class, even after the potentials are tilted. -/
structure Rules (N : ℕ) (x y : G) (T : ℕ) (C η : ℝ) : Prop where
  tie : ∀ (σ : Bool) {f}, Budget N x y C f →
    |optimum N x y (axis σ) T f - optimum N x y (axis (!σ)) T f| ≤ η
  sub : ∀ (σ : Bool) {f g}, Budget N x y C f → Budget N x y C g →
    optimum N x y (axis σ) T (f ⊓ g) + optimum N x y (axis σ) T (f ⊔ g) ≤
      optimum N x y (axis σ) T f + optimum N x y (axis σ) T g + η

variable [NeZero L] [NeZero N]

omit [AddCommGroup G] [Fintype G] in
theorem field_min (N : ℕ) (f g : G → ℝ) : field N (f ⊓ g) = field N f ⊓ field N g := by
  funext z
  exact mul_min_of_nonneg _ _ (Nat.cast_nonneg _)

omit [AddCommGroup G] [Fintype G] in
theorem field_max (N : ℕ) (f g : G → ℝ) : field N (f ⊔ g) = field N f ⊔ field N g := by
  funext z
  exact mul_max_of_nonneg _ _ (Nat.cast_nonneg _)

variable {m : ℕ} {p : ℝ}

theorem Observations.norm (a : Observations L H N m p D η) (he : sIh ≤ sIc)
    (s : Bool) {f : Space L N → ℝ} (h : Test L N D (field N f)) :
    |optimum N (X L N) (Y L N) (axis s) (H*N) f -
      optimum N (X L N) (Y L N) (axis (!s)) (H*N) f| ≤ 5*η := by
  rw [optimum,optimum,← sub_div,abs_div,abs_of_pos (res_pos N),div_le_iff₀ (res_pos N),
    mul_comm (5*η)]
  exact a.tie he s h

theorem Observations.lattice (a : Observations L H N m p D η) (he : sIh ≤ sIc)
    (s : Bool) {f g : Space L N → ℝ} (h : Test L N D (field N f)) (e : Test L N D (field N g)) :
    let P := optimum N (X L N) (Y L N) (axis s) (H*N)
    P (f ⊓ g) + P (f ⊔ g) ≤ P f + P g + 4*η := by
  simp only [optimum,field_min,field_max,← add_div]
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (res_pos N)]
  have b := a.submod he s h e
  dsimp only at b
  linarith only [b]

theorem rules_of_polish (a : CanPolish L N C D (η/12))
    (b : Observations L H N m p D (η/12)) (he : 0 < η) (le : sIh ≤ sIc) :
    Rules N (X L N) (Y L N) (H*N) C η := by
  let P σ := optimum N (X L N) (Y L N) (axis σ) (H*N)
  have lip (σ f g) : |P σ f - P σ g| ≤ gap f g := optimum_lip _ _ _ _ _ _ _
  constructor
  · intro σ f h
    let τ := !σ
    obtain ⟨g,hg,q⟩ := a h
    have t : |P σ g - P τ g| ≤ 5*(η/12) := b.norm le σ hg
    apply (abs_sub_le _ (P σ g) _).trans
    apply (add_le_add (lip σ f g) (abs_sub_le _ (P τ g) _)).trans
    rw [abs_sub_comm (P τ g)]
    linarith only [t,q,lip τ f g,he]
  intro σ f g h k
  obtain ⟨u,hu,p⟩ := a h
  obtain ⟨v,hv,q⟩ := a k
  have s : P σ (u ⊓ v) + P σ (u ⊔ v) ≤ P σ u + P σ v + 4*(η/12) :=
    b.lattice le σ hu hv
  change P σ _ + P σ _ ≤ P σ _ + P σ _ + η
  linarith only [s,p,q,he,(abs_le.mp (lip σ f u)).1,(abs_le.mp (lip σ g v)).1,
    (abs_le.mp ((lip σ _ _).trans (inf_gap f g u v))).2,
    (abs_le.mp ((lip σ _ _).trans (sup_gap f g u v))).2]

def Prepared (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N → Rules N (X L N) (Y L N) (H*N) C η

theorem rules (he : sIh ≤ sIc) (o : Odd L) (hc : 0 ≤ C) (hp : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ d in atTop, ∀ᶠ N in atTop, Prepared L H d N C η := by
  have q : 0 < η/12 := by positivity
  obtain ⟨D,hD,a⟩ := approximation L hc q
  filter_upwards [moment o hD q] with H b
  filter_upwards [b] with d u
  filter_upwards [a,u] with N z c
  intro inst odd dvd
  obtain ⟨m,p,t⟩ := c odd dvd
  exact rules_of_polish z t hp he

end
end DiamondDimerizationEntropy.Mesh
