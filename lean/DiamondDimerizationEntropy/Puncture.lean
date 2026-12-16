module

public import DiamondDimerizationEntropy.Switch
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Punctured bipartite permanents

The one-pair argument follows the injection in Kenyon, Randall
and Sinclair, *Approximating the number of monomer-dimer coverings
of a lattice*, proof of Theorem 6.
-/
@[expose] public section

namespace DiamondDimerizationEntropy
namespace Dimer

open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {G A B : Mask ι} {I J K L : Finset ι}
variable {u v w z : ι}

def addBond (A : Mask ι) (w v : ι) : Mask ι := fun i j => (i = w ∧ j = v) ∨ A i j

theorem Legal.add (a : Legal G A I J) (hw : w ∈ I) (hv : v ∈ J) (e : G w v) :
    Legal G (addBond A w v) (I.erase w) (J.erase v) := by
  constructor
  · rintro i j (⟨rfl,rfl⟩ | h)
    · exact e
    · exact a.sub i j h
  · intro i
    by_cases hi : i = w
    · subst i
      have noEdge (j) : ¬A w j := fun h => a.left h hw
      simp [row, addBond, noEdge]
    · have h : row (addBond A w v) i = row A i := by simp [row,addBond,hi]
      simp [h, a.rows, hi]
  · intro j
    by_cases hj : j = v
    · subst j
      have noEdge (i) : ¬A i v := fun h => a.right h hv
      simp [col, addBond, noEdge]
    · have h : col (addBond A w v) j = col A j := by simp [col,addBond,hj]
      simp [h,a.cols,hj]

omit [Fintype ι] in
theorem addBond_inj {A B : Mask ι} (ha : ¬ A w v) (hb : ¬ B w v)
    (h : addBond A w v = addBond B w v) : A = B := by
  funext i j
  have hj := congrFun (congrFun h i) j
  by_cases hi : i = w ∧ j = v
  · rcases hi with ⟨rfl,rfl⟩
    simp [ha,hb]
  · simpa [addBond,hi] using hj

/-- Exactly one copy receives the new edge. -/
def complete (u w v : ι) (P : Mask ι × Mask ι) : Mask ι × Mask ι :=
  let Q := exchange u P
  if Rows P.1 P.2 u w then (addBond Q.1 w v, Q.2) else (Q.1, addBond Q.2 w v)

theorem complete_valid (a : Legal G A {u} {v}) (b : Legal G B {w} {z})
    (e : G w v) (hw : u ≠ w) (hz : z ≠ v) :
    complete u w v (A,B) ∈ fillings G ∅ ∅ ×ˢ fillings G {u} {z} := by
  simp only [complete,exchange]
  rcases switch_near a b with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hu : ¬Rows A B u w := by
      intro h
      have hr := h₁.rows w
      simp [swap_row,h,b.rows] at hr
    rw [ite_eq_right hu,mem_product,mem_fillings,mem_fillings]
    refine ⟨h₁,?_⟩
    have hw' : ({u,w} : Finset ι).erase w = {u} := by ext i; simp; grind
    have hz' : ({v,z} : Finset ι).erase v = {z} := by ext i; simp; grind
    simpa only [hw',hz'] using h₂.add (by simp : w ∈ ({u,w} : Finset ι)) (by simp) e
  · have hu : Rows A B u w := by
      by_contra h
      have hr := h₁.rows w
      simp [swap_row,h,a.rows,hw.symm] at hr
    rw [ite_eq_left hu,mem_product,mem_fillings,mem_fillings]
    exact ⟨by simpa using h₁.add (mem_singleton_self _) (mem_singleton_self _) e, h₂⟩

theorem complete_inj (u v w z : ι) (G : Mask ι) :
    Set.InjOn (complete u w v)
      (↑(fillings G {u} {v} ×ˢ fillings G {w} {z}) : Set (Mask ι × Mask ι)) := by
  have holes {X Y : Mask ι} (a : Legal G X {u} {v}) (b : Legal G Y {w} {z}) :
      ¬swapRows X Y u w v ∧ ¬swapRows Y X u w v := by
    have hx : ¬X w v := fun h => a.right h (mem_singleton_self v)
    have hy : ¬Y w v := fun h => b.left h (mem_singleton_self w)
    simp [swapRows,hx,hy]
  rintro ⟨A,B⟩ hab ⟨A',B'⟩ hab' he
  simp only [mem_coe,mem_product,mem_fillings] at hab hab'
  obtain ⟨hA,hB⟩ := holes hab.1 hab.2
  obtain ⟨hA',hB'⟩ := holes hab'.1 hab'.2
  apply (exchange_twice u).injective
  simp only [complete,exchange] at he
  split at he <;> split at he <;> rw [Prod.mk.injEq] at he
  · exact Prod.ext (addBond_inj hA hA' he.1) he.2
  · exact False.elim (hA' (he.1 ▸ (show addBond (swapRows A B u) w v w v from Or.inl ⟨rfl,rfl⟩)))
  · exact False.elim (hA (he.1.symm ▸ (show addBond (swapRows A' B' u) w v w v from Or.inl ⟨rfl,rfl⟩)))
  · exact Prod.ext he.1 (addBond_inj hB hB' he.2)

theorem cross_bound (e : G w v) (hw : u ≠ w) (hz : z ≠ v) :
    D G {u} {v} * D G {w} {z} ≤ D G ∅ ∅ * D G {u} {z} := by
  have h := card_le_card_of_injOn (t := fillings G ∅ ∅ ×ˢ fillings G {u} {z})
    _ (by
      rintro ⟨A,B⟩ h
      simp only [mem_coe,mem_product,mem_fillings] at h
      exact complete_valid h.1 h.2 e hw hz) (complete_inj u v w z G)
  simpa only [card_product,D] using h

theorem adjacent_bound (e : G u v) : D G {u} {v} ≤ D G ∅ ∅ := by
  apply card_le_card_of_injOn (fun A => addBond A u v)
  · intro A hA
    have a := mem_fillings.mp hA
    apply mem_fillings.mpr
    simpa using a.add (mem_singleton_self _) (mem_singleton_self _) e
  · intro A hA B hB he
    exact addBond_inj (fun h => (mem_fillings.mp hA).left h (mem_singleton_self _))
      (fun h => (mem_fillings.mp hB).left h (mem_singleton_self _)) he

/-- Transitivity on rows through bipartition-preserving graph maps. -/
def TransitiveRows (G : Mask ι) :=
  ∀ u w, ∃ e f : ι ≃ ι, e u = w ∧ ∀ i j, G i j ↔ G (e i) (f j)

def permute (e f : ι ≃ ι) (A : Mask ι) : Mask ι :=
  fun i j => A (e.symm i) (f.symm j)

theorem permute_bound (e f : ι ≃ ι) (h : ∀ i j, G i j ↔ G (e i) (f j)) :
    D G {u} {v} ≤ D G {e u} {f v} := by
  apply card_le_card_of_injOn (permute e f)
  · intro A hA
    have a := mem_fillings.mp hA
    apply mem_fillings.mpr
    constructor
    · intro i j hij
      simpa using (h _ _).mp (a.sub _ _ hij)
    · intro i
      have hr : row (permute e f A) i = row A (e.symm i) := by
        exact f.symm.sum_comp (fun j => if A (e.symm i) j then 1 else (0 : ℕ))
      simp [hr,a.rows,Equiv.symm_apply_eq]
    · intro j
      have hc : col (permute e f A) j = col A (f.symm j) := by
        exact e.symm.sum_comp (fun i => if A i (f.symm j) then 1 else (0 : ℕ))
      simp [hc,a.cols,Equiv.symm_apply_eq]
  · intro A _ B _ he
    funext i j
    simpa [permute] using congrFun (congrFun he (e i)) (f j)

/-- A prescribed pair of opposite holes leaves at most as many
matchings as the closed graph. No transitivity on edges is needed. -/
theorem puncture_one (ht : TransitiveRows G) (hne : ∀ v, ∃ w, G w v) (u v : ι) :
    D G {u} {v} ≤ D G ∅ ∅ := by
  obtain ⟨y,_,hmax⟩ := exists_max_image (univ : Finset ι) (fun j => D G {u} {j})
    ⟨v,mem_univ _⟩
  refine le_trans (hmax v (mem_univ _)) ?_
  by_cases hy : G u y
  · exact adjacent_bound hy
  obtain ⟨w,hw⟩ := hne y
  obtain ⟨e,f,hu,h⟩ := ht u w
  have huw : u ≠ w := by rintro rfl; exact hy hw
  have hfy : f y ≠ y := by
    intro he
    apply hy
    rw [h u y,hu,he]
    exact hw
  have hm := permute_bound (u := u) (v := y) e f h
  rw [hu] at hm
  by_cases hz : D G {u} {y} = 0
  · exact hz ▸ Nat.zero_le _
  have hc := calc
    D G {u} {y} * D G {u} {y} ≤ D G {u} {y} * D G {w} {f y} :=
      Nat.mul_le_mul_left _ hm
    _ ≤ D G ∅ ∅ * D G {u} {f y} := cross_bound hw huw hfy
    _ ≤ D G ∅ ∅ * D G {u} {y} := Nat.mul_le_mul_left _ (hmax (f y) (mem_univ _))
  exact Nat.le_of_mul_le_mul_right hc (Nat.pos_of_ne_zero hz)

theorem multi_step (G : Mask ι) (I J : Finset ι) (hu : u ∈ I) :
    D G I J * D G ∅ ∅ ≤ ∑ v ∈ J, D G (I.erase u) (J.erase v) * D G {u} {v} := by
  let out (v : ι) := fillings G (I.erase u) (J.erase v) ×ˢ fillings G {u} {v}
  have h := card_le_card_of_injOn (s := fillings G I J ×ˢ fillings G ∅ ∅)
    (t := J.biUnion out) (exchange u) (by
      rintro ⟨A,B⟩ hab
      simp only [mem_coe,mem_product,mem_fillings] at hab
      obtain ⟨v,hv,hA,hB⟩ := switch_perfect hab.1 hab.2 hu
      exact mem_biUnion.mpr ⟨v,hv,mem_product.mpr
        ⟨mem_fillings.mpr hA,mem_fillings.mpr hB⟩⟩)
      (exchange_twice u).injective.injOn
  simpa only [out,card_product,D] using le_trans h card_biUnion_le

theorem puncture_many (ht : TransitiveRows G) (hne : ∀ v, ∃ w, G w v)
    (hp : 0 < D G ∅ ∅) (I J : Finset ι) (he : I.card = J.card) :
    D G I J ≤ I.card.factorial * D G ∅ ∅ := by
  induction I using Finset.strongInductionOn generalizing J with
  | _ I ih =>
    by_cases hi : I = ∅
    · subst I
      have : J = ∅ := card_eq_zero.mp he.symm
      simp [this]
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hi
    have hstep (v : ι) (hv : v ∈ J) :
        D G (I.erase u) (J.erase v) * D G {u} {v} ≤
          ((I.erase u).card.factorial * D G ∅ ∅) * D G ∅ ∅ := by
      have hall := ih (I.erase u) (erase_ssubset hu) (J.erase v)
        (by rw [card_erase_of_mem hu,card_erase_of_mem hv,he])
      exact Nat.mul_le_mul hall (puncture_one ht hne u v)
    apply Nat.le_of_mul_le_mul_right _ hp
    refine le_trans (multi_step G I J hu) (le_trans (sum_le_sum hstep) ?_)
    have hcard : J.card = (I.erase u).card + 1 := by
      rw [← he,card_erase_of_mem hu]
      have := card_pos.mpr ⟨u,hu⟩
      omega
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,he,hcard,Nat.factorial_succ]
    simp only [Nat.mul_assoc,le_refl]

end
end Dimer
end DiamondDimerizationEntropy
