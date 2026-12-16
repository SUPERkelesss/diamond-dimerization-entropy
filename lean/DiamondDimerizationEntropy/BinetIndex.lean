module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetIndex.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace DiamondDimerizationEntropy.Minors
open Finset

abbrev Pick (ι : Type) (k : ℕ) := {s : Finset ι // s.card = k}

variable {ι : Type} [LinearOrder ι] {k : ℕ}

def enum (s : Pick ι k) : Fin k ↪o ι := s.val.orderEmbOfFin s.property

theorem enum_range (s : Pick ι k) : Set.range (enum s) = ↑s.val :=
  range_orderEmbOfFin _ _

private def arrange (p : Pick ι k × Equiv.Perm (Fin k)) (i : Fin k) := enum p.1 (p.2 i)

private theorem arrange_inj : Function.Injective (arrange (ι := ι) (k := k)) := by
  have image (s : Pick ι k) (e : Equiv.Perm (Fin k)) :
      Set.range (arrange (s,e)) = ↑s.val := by
    change Set.range ((enum s) ∘ e) = _
    rw [e.surjective.range_comp,enum_range]
  rintro ⟨s,e⟩ ⟨t,d⟩ eq
  have st : s = t := Subtype.ext (Finset.coe_injective (by rw [← image s e,eq,image]))
  subst t
  exact Prod.ext rfl (Equiv.ext fun i => (enum s).injective (congrFun eq i))

private theorem arrange_surj (p : Fin k → ι) (hp : Function.Injective p) :
    ∃ a, arrange a = p := by
  let s : Pick ι k := ⟨univ.image p,by rw [card_image_of_injective _ hp,card_univ,Fintype.card_fin]⟩
  have mem (i : Fin k) : ∃ j, enum s j = p i := by
    change p i ∈ Set.range (enum s)
    rw [enum_range]
    exact mem_image_of_mem _ (mem_univ i)
  choose g hg using mem
  have inj : Function.Injective g := fun i j h => hp (by rw [← hg i,h,hg])
  exact ⟨(s,Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)),funext hg⟩

theorem enumerate [Fintype ι] (f : (Fin k → ι) → ℂ)
    (zero : ∀ p, ¬Function.Injective p → f p = 0) :
    (∑ p, f p) = ∑ s : Pick ι k, ∑ e : Equiv.Perm (Fin k), f (fun i => enum s (e i)) := by
  classical
  calc
    _ = ∑ p ∈ univ.image arrange, f p := by
      symm
      apply sum_subset (subset_univ _)
      intro p _ hn
      exact zero p fun hp => by
        obtain ⟨a,rfl⟩ := arrange_surj p hp
        exact hn (mem_image_of_mem _ (mem_univ a))
    _ = ∑ a : Pick ι k × Equiv.Perm (Fin k), f (arrange a) := sum_image arrange_inj.injOn
    _ = _ := Fintype.sum_prod_type _

end DiamondDimerizationEntropy.Minors
