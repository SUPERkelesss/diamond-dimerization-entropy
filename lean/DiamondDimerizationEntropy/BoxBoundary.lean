module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BoxBoundary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PhysicalBoxes
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Ring

/-! Parametrize the five exceptional faces with multiplicity.
Taking the image discards repeated ports, including on unit axes. -/

@[expose] public section
namespace DiamondDimerizationEntropy.BoxBoundary
open PhysicalBoxes TorusGeometry AxisTiling Finset
noncomputable section

private abbrev Face (a b h : ℕ) :=
  Q a b ⊕ (Bool × Fin h × ZMod b) ⊕ (Bool × Fin h × ZMod a)

variable (D : Type*) [Fintype D] [DecidableEq D]
    (u v w a b h : ℕ) [NeZero u] [NeZero v] [NeZero a] [NeZero b] [NeZero h]

private def site (d : D) : Face a b h → Site D a b h
  | .inl q => ((AxisTiling.last h,d),q)
  | .inr (.inl (s,i,y)) => ((i,d),(if s then zlast a else 0),y)
  | .inr (.inr (s,i,x)) => ((i,d),x,if s then zlast b else 0)

theorem exists_boundary :
    ∃ D₀ : Finset (Site D (u*a) (v*b) (w*h) × Fin 4),
      (∀ p ∉ D₀, Interior D a b h (divide D u v w a b h p.1).2) ∧
      D₀.card ≤ 4 * (w*u*v) * Fintype.card D * (a*b + 2*h*b + 2*h*a) := by
  let I := Fin 4 × Copies u v w × D × Face a b h
  let e := divide D u v w a b h
  let F : I → Site D (u*a) (v*b) (w*h) × Fin 4 :=
    fun z => (e.symm (z.2.1,site D a b h z.2.2.1 z.2.2.2), z.1)
  refine ⟨univ.image F,?_,?_⟩
  · rintro ⟨x,k⟩ hn
    have avoid (j : Copies u v w) (d : D) (q : Face a b h) :
        e x ≠ (j, site D a b h d q) := by
      intro he
      apply hn
      refine mem_image.mpr ⟨(k,j,d,q),mem_univ _,?_⟩
      change (e.symm (j,site D a b h d q),k) = (x,k)
      rw [← he,e.symm_apply_apply]
    change Interior D a b h (e x).2
    generalize e x = z at avoid ⊢
    rcases z with ⟨j,⟨i,d⟩,x,y⟩
    change i ≠ AxisTiling.last h ∧ x ≠ 0 ∧ x ≠ zlast a ∧ y ≠ 0 ∧ y ≠ zlast b
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro rfl
      exact avoid j d (.inl (x,y)) rfl
    · rintro rfl
      exact avoid j d (.inr (.inl (false,i,y))) rfl
    · rintro rfl
      exact avoid j d (.inr (.inl (true,i,y))) rfl
    · rintro rfl
      exact avoid j d (.inr (.inr (false,i,x))) rfl
    · rintro rfl
      exact avoid j d (.inr (.inr (true,i,x))) rfl
  · apply Finset.card_image_le.trans
    rw [card_univ]
    simp only [I, Copies, Face, Q, Fintype.card_prod, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_bool, ZMod.card]
    exact le_of_eq (by ring)

end
end DiamondDimerizationEntropy.BoxBoundary
