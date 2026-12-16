module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsStrict.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyEntropy
public import DiamondDimerizationEntropy.FacetStrict

/-! Strict concavity off the six edges of the current polytope.
The interior argument uses uniqueness of finite-field contacts. On a
facet the appropriate supporting field acts on the facet alone. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Set Honey FacetStrict Lobachevsky
noncomputable section
variable {a b : Tilt} {i j : Fin 4}

theorem contact_unique {h : Tilt} (ha : a ∈ contacts h) (hb : b ∈ contacts h) : a = b :=
  face_unique.unique ha hb

theorem midpoint_mem (ha : a ∈ domain) (hb : b ∈ domain) : midpoint a b ∈ domain := by
  rw [show midpoint a b = mix (1/2) (1/2) a b by funext k; unfold midpoint mix; ring]
  exact mix_mem ha hb (by norm_num) (by norm_num) (by norm_num)

private theorem strict_zero (ha : a ∈ domain) (hb : b ∈ domain) (ne : a ≠ b)
    (l : a i = 0) (r : b i = 0)
    (hi : ∀ j, j ≠ i → midpoint a b j ∈ Ioo 0 1) :
    (entropy a + entropy b)/2 < entropy (midpoint a b) := by
  let p := Equiv.swap 3 i
  have e : p 3 = i := Equiv.swap_apply_left _ _
  have fa : a ∘ p ∈ face := ⟨permute_mem _ ha, by rw [Function.comp_apply,e,l]⟩
  have fb : b ∘ p ∈ face := ⟨permute_mem _ hb, by rw [Function.comp_apply,e,r]⟩
  have m : OpenFace (midpoint a b ∘ p) := by
    refine ⟨⟨permute_mem _ (midpoint_mem ha hb),?_⟩,fun j h => hi (p j)
      (fun he => h (p.injective (he.trans e.symm)))⟩
    rw [Function.comp_apply,e,midpoint,l,r]
    norm_num
  have d : a ∘ p ≠ b ∘ p := fun h => ne (p.surjective.injective_comp_right h)
  have g := face_strict fa fb d m
  change (entropy (a ∘ p) + entropy (b ∘ p))/2 < entropy (midpoint a b ∘ p) at g
  rwa [swap_entropy _ _ ha,swap_entropy _ _ hb,swap_entropy _ _ (midpoint_mem ha hb)] at g

private theorem sum_inside (ha : a ∈ domain) (hb : b ∈ domain) (h : ¬ Shared (a i) (b i)) :
    0 < a i + b i ∧ a i + b i < 2 := by
  obtain ⟨la,ua⟩ := ha.1 i
  obtain ⟨lb,ub⟩ := hb.1 i
  constructor
  · by_contra! no
    exact h ⟨by linarith, Or.inl (by linarith)⟩
  by_contra! no
  exact h ⟨by linarith, Or.inr (by linarith)⟩

/-- At most one coordinate is fixed to a common endpoint. -/
theorem entropy_strict (ha : a ∈ domain) (hb : b ∈ domain) (ne : a ≠ b)
    (off : ∀ i j, i ≠ j → Shared (a i) (b i) → ¬ Shared (a j) (b j)) :
    (entropy a + entropy b)/2 < entropy (midpoint a b) := by
  by_cases e : ∃ i, Shared (a i) (b i)
  · obtain ⟨i,h⟩ := e
    have mid (j : Fin 4) (n : j ≠ i) : midpoint a b j ∈ Ioo 0 1 := by
      obtain ⟨l,r⟩ := sum_inside ha hb (off i j n.symm h)
      unfold midpoint; constructor <;> linarith
    rcases h with ⟨eq,zero|one⟩
    · exact strict_zero ha hb ne zero (eq.symm.trans zero) mid
    exact (ne (same_vertex ha hb one (eq.symm.trans one))).elim
  exact face_unique.strict ha hb ne (fun i => sum_inside ha hb (fun h => e ⟨i,h⟩))

private theorem face_edge (ha : a ∈ face) (e : a 2 = 0 ∨ a 2 = 1) : entropy a = 0 := by
  rw [face_entropy ha]
  have s := face_sum ha
  rcases e with z|o
  · rw [z,f_zero,show a 1 = 1-a 0 by linarith,mirror _ (ha.1.1 0)]
    ring
  have l := (ha.1.1 0).1
  have r := (ha.1.1 1).1
  rw [o,f_one,show a 0 = 0 by linarith,show a 1 = 0 by linarith,f_zero]
  ring

private theorem edge_zero (ha : a ∈ domain) (n : i ≠ j) (l : a i = 0)
    (r : a j = 0 ∨ a j = 1) : entropy a = 0 := by
  let p := Equiv.swap 3 i
  let k := p.symm j
  let q := Equiv.swap 2 k
  have e : p 3 = i := Equiv.swap_apply_left _ _
  have h : k ≠ 3 := fun u => n (e.symm.trans ((congrArg p u.symm).trans (p.apply_symm_apply j)))
  have f : q 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) h.symm
  have g : p (q 2) = j := by rw [show q 2 = k from Equiv.swap_apply_left _ _]; exact p.apply_symm_apply j
  have m := permute_mem p ha
  rw [← swap_entropy 3 i ha,← swap_entropy 2 k m]
  apply face_edge ⟨permute_mem q m,?_⟩
  · simpa only [Function.comp_apply,g] using r
  · change a (p (q 3)) = 0
    rw [f,e,l]

theorem entropy_edge (ha : a ∈ domain) (n : i ≠ j)
    (l : Shared (a i) (a i)) (r : Shared (a j) (a j)) : entropy a = 0 := by
  rcases l.2 with z|o
  · exact edge_zero ha n z r.2
  exact edge_zero ha n.symm (other_zero ha o n.symm) l.2

end
end DiamondDimerizationEntropy.PairGraph
