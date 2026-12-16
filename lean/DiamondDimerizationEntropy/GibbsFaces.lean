module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsFaces.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsSymmetry
public import DiamondDimerizationEntropy.GibbsSeparation
public import DiamondDimerizationEntropy.GibbsEntropy

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

theorem twice_swap (i j : Fin 4) (a : Tilt) :
    (a ∘ Equiv.swap i j) ∘ Equiv.swap i j = a := by funext x; simp

theorem permute_work (p : Equiv.Perm (Fin 4)) (h a : Tilt) :
    work (h ∘ p) (a ∘ p) = work h a := Equiv.sum_comp p (fun i => h i*a i)

theorem permute_mem (p : Equiv.Perm (Fin 4)) (ha : a ∈ domain) : a ∘ p ∈ domain :=
  ⟨fun i => ha.1 (p i),(Equiv.sum_comp p a).trans ha.2⟩

theorem swap_contact (i j : Fin 4) (ha : a ∈ contacts h) :
    a ∘ Equiv.swap i j ∈ contacts (h ∘ Equiv.swap i j) := by
  refine ⟨permute_mem _ ha.1,fun k => ?_⟩
  have x := ha.2 (k ∘ Equiv.swap i j)
  rw [work_sub,swap_bulkP] at x
  rw [work_sub,permute_work,swap_bulkP]
  have eq := permute_work (Equiv.swap i j) (k ∘ Equiv.swap i j) a
  simp only [twice_swap] at eq
  rw [eq]
  exact x

theorem swap_entropy (i j : Fin 4) (ha : a ∈ domain) :
    entropy (a ∘ Equiv.swap i j) = entropy a := by
  have l {x : Tilt} (hx : x ∈ domain) : entropy (x ∘ Equiv.swap i j) ≤ entropy x := by
    refine le_entropy fun k => ?_
    have c := entropy_le (permute_mem (Equiv.swap i j) hx) (k ∘ Equiv.swap i j)
    rwa [permute_work,swap_bulkP] at c
  apply le_antisymm (l ha)
  simpa only [twice_swap] using
    l (permute_mem (Equiv.swap i j) ha)

theorem Exposed.swap {v : Tilt} (e : Exposed h a v) (i j : Fin 4) :
    Exposed (h ∘ Equiv.swap i j) (a ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) := by
  refine ⟨swap_contact _ _ e.1,?_⟩
  intro x hx k
  have u := swap_contact i j hx
  simp only [twice_swap] at u
  have y := e.2 _ u (Equiv.swap i j k)
  rw [permute_work]
  have w := permute_work (Equiv.swap i j) v (x ∘ Equiv.swap i j)
  simp only [twice_swap] at w
  rw [w]
  simpa using y

theorem exposed_equal {v w : Tilt} (e : Exposed h a v) (g : Exposed h b w)
    (p : ∀ i, 0 < a i+b i ∧ a i+b i < 2) : a = b := by
  funext i
  simpa using vertical_eq (e.swap 3 i) (g.swap 3 i) (fun j => p _)

/-- If there is coexistence at a finite field, two distinct exposed
states must share a saturated port. -/
theorem contact_boundary (x : a ∈ contacts h) (y : b ∈ contacts h) (ne : a ≠ b) :
    ∃ u ∈ contacts h, ∃ v ∈ contacts h, u ≠ v ∧
      ∃ i, (u i = 0 ∧ v i = 0) ∨ (u i = 1 ∧ v i = 1) := by
  obtain ⟨u,v,l,p,q,t⟩ := diameter h a b x y ne
  refine ⟨u,p.1,v,q.1,t,?_⟩
  by_contra! no
  apply t
  apply exposed_equal p q
  intro i
  obtain ⟨hu,hu'⟩ := p.1.1.1 i
  obtain ⟨hv,hv'⟩ := q.1.1.1 i
  constructor
  · by_contra! bad
    exact (no i).1 (by linarith) (by linarith)
  by_contra! bad
  exact (no i).2 (by linarith) (by linarith)

end

end DiamondDimerizationEntropy.PairGraph
