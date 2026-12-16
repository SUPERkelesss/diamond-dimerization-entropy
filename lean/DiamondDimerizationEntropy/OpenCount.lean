module

public import DiamondDimerizationEntropy.Puncture
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Free stubs on a finite bipartite graph

The two subsets of E specify the occupied V-stubs and U-stubs,
respectively. Their endpoint maps must be injective on the chosen
subsets. All released bonds are unavailable to the remaining matching.
-/

@[expose] public section

namespace DiamondDimerizationEntropy
namespace Dimer

open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {G A B : Mask ι} {I J K L : Finset ι}
variable {u v w z : ι}

variable {E : Type*} [Fintype E]

def released (G : Mask ι) (l r : E → ι) : Mask ι :=
  fun i j => G i j ∧ ¬∃ e, l e = i ∧ r e = j

def stubCount (G : Mask ι) (l r : E → ι) (s t : Finset E) :=
  if Set.InjOn l s ∧ Set.InjOn r t then
    D (released G l r) (s.image l) (t.image r)
  else 0

def openCount (G : Mask ι) (l r : E → ι) :=
  ∑ s : Finset E, ∑ t : Finset E, stubCount G l r s t

theorem D_mono (h : ∀ i j, A i j → G i j) : D A I J ≤ D G I J := by
  apply card_le_card
  intro X hx
  obtain ⟨hs,hr,hc⟩ := mem_fillings.mp hx
  exact mem_fillings.mpr ⟨fun i j u => h i j (hs i j u),hr,hc⟩

theorem D_pos_card (h : 0 < D G I J) : I.card = J.card := by
  obtain ⟨X,hX⟩ := card_pos.mp h
  exact hole_count (mem_fillings.mp hX)

theorem stub_bound (ht : TransitiveRows G) (hne : ∀ v, ∃ w, G w v)
    (hp : 0 < D G ∅ ∅) (l r : E → ι) (s t : Finset E) :
    stubCount G l r s t ≤ (Fintype.card E).factorial * D G ∅ ∅ := by
  unfold stubCount
  split
  · refine le_trans (D_mono (G := G) (fun _ _ h => h.1)) ?_
    rcases Nat.eq_zero_or_pos (D G (s.image l) (t.image r)) with hz | hpos
    · rw [hz]
      exact Nat.zero_le _
    refine le_trans (puncture_many ht hne hp _ _ (D_pos_card hpos)) ?_
    exact Nat.mul_le_mul_right _ (Nat.factorial_le (le_trans card_image_le (card_le_univ s)))
  · exact Nat.zero_le _

/-- Logarithmic cost O(r log(r+1)), independent of the size of the ambient graph. -/
theorem open_bound (ht : TransitiveRows G) (hne : ∀ v, ∃ w, G w v)
    (hp : 0 < D G ∅ ∅) (l r : E → ι) :
    openCount G l r ≤ 4 ^ Fintype.card E * (Fintype.card E).factorial * D G ∅ ∅ := by
  unfold openCount
  refine le_trans (sum_le_sum (fun s _ => sum_le_sum (fun t _ =>
    stub_bound ht hne hp l r s t))) ?_
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_finset]
  rw [← Nat.mul_assoc,← mul_pow]
  simp [Nat.mul_assoc]

section Cayley
variable {T : Type*} [Fintype T] [AddCommGroup T]

/-- Both colour classes are indexed by T. Allowed offsets are S. -/
def cayley (S : Finset T) : Mask T := fun x y => y - x ∈ S

omit [Fintype T] in
theorem cayley_transitive (S : Finset T) : TransitiveRows (cayley S) := by
  intro u w
  let e : T ≃ T := { toFun := fun x => x + (w-u)
                     invFun := fun x => x - (w-u)
                     left_inv := fun x => add_sub_cancel_right x _
                     right_inv := fun x => sub_add_cancel x _ }
  refine ⟨e,e,?_,?_⟩
  · change u + (w-u) = w
    rw [add_comm,sub_add_cancel]
  · intro i j
    change j-i ∈ S ↔ (j+(w-u))-(i+(w-u)) ∈ S
    rw [add_sub_add_right_eq_sub]

theorem cayley_bound {S : Finset T} (h : (0 : T) ∈ S) (l r : E → T) :
    openCount (cayley S) l r ≤
      4 ^ Fintype.card E * (Fintype.card E).factorial * D (cayley S) ∅ ∅ := by
  have e (i : T) : cayley S i i := by simpa [cayley] using h
  apply open_bound (cayley_transitive S) (fun v => ⟨v,e v⟩) _ l r
  apply card_pos.mpr
  refine ⟨fun i j => i = j, mem_fillings.mpr ⟨?_,?_,?_⟩⟩
  · rintro i _ rfl
    exact e i
  · intro i
    simp [row]
  · intro j
    simp [col]
end Cayley

abbrev Cell (a b c : ℕ) := ZMod a × ZMod b × ZMod c

def cubic (a b c : ℕ) : Mask (Cell a b c) :=
  cayley {0,(1,0,0),(0,1,0),(0,0,1)}

/-- The unpriced cut estimate in the periodic cubic diamond net. -/
theorem cubic_open_bound (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c]
    (l r : E → Cell a b c) :
    openCount (cubic a b c) l r ≤
      4 ^ Fintype.card E * (Fintype.card E).factorial * D (cubic a b c) ∅ ∅ := by
  unfold cubic
  exact cayley_bound (by simp) l r

end
end Dimer
end DiamondDimerizationEntropy
