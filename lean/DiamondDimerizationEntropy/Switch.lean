module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.GCongr

/-!
# Switching one alternating component

A mask is a zero-one biadjacency matrix, represented by its support.
Rows and columns are separate copies of the same finite type. The
underlying allowed-edge relation need not be symmetric.
-/
@[expose] public section

namespace DiamondDimerizationEntropy
namespace Dimer

open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]
abbrev Mask (ι : Type*) := ι → ι → Prop

def row (A : Mask ι) (i : ι) : ℕ := ∑ j, if A i j then 1 else 0

def col (A : Mask ι) (j : ι) : ℕ := ∑ i, if A i j then 1 else 0

structure Legal (G A : Mask ι) (I J : Finset ι) : Prop where
  sub : ∀ i j, A i j → G i j
  rows : ∀ i, row A i = if i ∈ I then 0 else 1
  cols : ∀ j, col A j = if j ∈ J then 0 else 1

def fillings (G : Mask ι) (I J : Finset ι) : Finset (Mask ι) :=
  univ.filter (fun A => Legal G A I J)

def D (G : Mask ι) (I J : Finset ι) : ℕ := (fillings G I J).card

@[simp] theorem mem_fillings {G A : Mask ι} {I J : Finset ι} :
    A ∈ fillings G I J ↔ Legal G A I J := by
  simp [fillings]

theorem sum_row_eq_sum_col (A : Mask ι) : ∑ i, row A i = ∑ j, col A j := by
  unfold row col
  exact sum_comm

variable {G A B : Mask ι} {I J : Finset ι}

theorem hole_count (h : Legal G A I J) : I.card = J.card := by
  have eq := sum_row_eq_sum_col A
  simp only [h.rows, h.cols] at eq
  have flip (p : Prop) [Decidable p] : (if p then 0 else 1 : ℕ) = if ¬p then 1 else 0 := by
    by_cases hp : p <;> simp [hp]
  simp only [flip] at eq
  simp only [sum_boole, Nat.cast_id, ← sdiff_eq_filter, card_sdiff_of_subset (subset_univ _)] at eq
  have hI := card_le_univ I
  have hJ := card_le_univ J
  simp only [card_univ] at eq
  omega

theorem Legal.left (h : Legal G A I J) {i j} (e : A i j) : i ∉ I := by
  intro hi
  have eq := h.rows i
  simp [hi, row] at eq
  exact eq e

theorem Legal.right (h : Legal G A I J) {i j} (e : A i j) : j ∉ J := by
  intro hj
  have eq := h.cols j
  simp [hj, col] at eq
  exact eq e

theorem Legal.uniqueRow (h : Legal G A I J) {i j k} (e : A i j) (f : A i k) : j = k := by
  have eq := h.rows i
  simp [row, h.left e] at eq
  exact card_le_one.mp eq.le j (by simp [e]) k (by simp [f])

theorem Legal.uniqueCol (h : Legal G A I J) {i k j} (e : A i j) (f : A k j) : i = k := by
  have eq := h.cols j
  simp [col, h.right e] at eq
  exact card_le_one.mp eq.le i (by simp [e]) k (by simp [f])

/-- Each step takes a B edge forwards and an A edge backwards.
The set of reachable rows will be unchanged by switching the component. -/
def Step (A B : Mask ι) (i k : ι) := ∃ j, B i j ∧ A k j

def Touch (A B : Mask ι) (i k : ι) :=
  ∃ j, (A i j ∨ B i j) ∧ (A k j ∨ B k j)

def Rows (A B : Mask ι) (u : ι) := Relation.ReflTransGen (Touch A B) u

def Cols (A B : Mask ι) (u j : ι) := ∃ i, Rows A B u i ∧ (A i j ∨ B i j)

def swapRows (A B : Mask ι) (u : ι) (i j : ι) : Prop :=
  if Rows A B u i then B i j else A i j

def exchange (u : ι) (P : Mask ι × Mask ι) : Mask ι × Mask ι :=
  (swapRows P.1 P.2 u, swapRows P.2 P.1 u)

section
omit [Fintype ι]

theorem rows_symm (A B : Mask ι) (u : ι) : Rows A B u = Rows B A u := by
  have ht : Touch A B = Touch B A := by
    funext i k
    simp only [Touch, or_comm]
  simp only [Rows, ht]

theorem cols_symm (A B : Mask ι) (u : ι) : Cols A B u = Cols B A u := by
  funext j
  simp only [Cols, rows_symm A B, or_comm]

theorem swap_rows_preserve (A B : Mask ι) (u : ι) :
    Rows (swapRows A B u) (swapRows B A u) u = Rows A B u := by
  have h (i j) : (swapRows A B u i j ∨ swapRows B A u i j) ↔ (A i j ∨ B i j) := by
    unfold swapRows
    rw [rows_symm B A]
    split <;> tauto
  have ht : Touch (swapRows A B u) (swapRows B A u) = Touch A B := by
    funext i k
    simp only [Touch, h]
  simp only [Rows, ht]

theorem exchange_twice (u : ι) : Function.Involutive (exchange u : Mask ι × Mask ι → _) := by
  have h (A B : Mask ι) : swapRows (swapRows A B u) (swapRows B A u) u = A := by
    funext i j
    rw [swapRows, swap_rows_preserve]
    simp only [swapRows, rows_symm B A]
    split <;> simp_all only
  rintro ⟨A,B⟩
  exact Prod.ext (h A B) (h B A)
end

variable {K L : Finset ι} {u v : ι}

/-- A second source cannot occur on the component of a missing A-row. -/
theorem source_component (a : Legal G A I J) (b : Legal G B K L) (hu : u ∈ I) :
    (∀ i, Rows A B u i → i ∈ I → i = u) ∧
    (∀ j, Cols A B u j → j ∉ L) := by
  let R := Relation.ReflTransGen (Step A B) u
  have hit {i j} (hi : R i) (e : A i j ∨ B i j) : ∃ k, R k ∧ B k j := by
    rcases e with e | e
    · rcases Relation.ReflTransGen.cases_tail hi with he | ⟨k,hk,l,ek,ei⟩
      · exact False.elim (a.left e (he.symm ▸ hu))
      · exact ⟨k,hk,a.uniqueRow ei e ▸ ek⟩
    · exact ⟨i,hi,e⟩
  have sub {i} (hi : Rows A B u i) : R i := by
    unfold Rows at hi
    induction hi with
    | refl => exact .refl
    | @tail x y _ e hx =>
      obtain ⟨j,ex,ey⟩ := e
      obtain ⟨k,hk,ek⟩ := hit hx ex
      rcases ey with ey | ey
      · exact Relation.ReflTransGen.tail hk ⟨j,ek,ey⟩
      · exact b.uniqueCol ek ey ▸ hk
  constructor
  · intro i hi hI
    rcases Relation.ReflTransGen.cases_tail (sub hi) with he | ⟨k,_,l,_,ei⟩
    · exact he
    · exact False.elim (a.left ei hI)
  · rintro j ⟨i,hi,e⟩
    obtain ⟨k,_,ek⟩ := hit (sub hi) e
    exact b.right ek

theorem swap_row (A B : Mask ι) (u i : ι) :
    row (swapRows A B u) i = if Rows A B u i then row B i else row A i := by
  by_cases h : Rows A B u i <;> simp [row, swapRows, h]

theorem swap_col (A B : Mask ι) (u j : ι) :
    col (swapRows A B u) j = if Cols A B u j then col B j else col A j := by
  have h (i : ι) (e : A i j ∨ B i j) : Rows A B u i ↔ Cols A B u j := by
    constructor
    · intro hi
      exact ⟨i, hi, e⟩
    · rintro ⟨k,hk,ek⟩
      exact Relation.ReflTransGen.tail hk ⟨j,ek,e⟩
  have ht (i : ι) : swapRows A B u i j ↔ (if Cols A B u j then B i j else A i j) := by
    by_cases he : A i j ∨ B i j
    · simp only [swapRows, h i he]
    · push Not at he
      simp [swapRows, he]
  by_cases hc : Cols A B u j <;> simp [col, ht, hc]

/-- Exchanging the two matchings swaps each reached row and column
sum, including when some edges are shared by the copies. -/
theorem swap_legal (a : Legal G A I J) (b : Legal G B K L) (u : ι) :
    Legal G (swapRows A B u)
      (I.filter (fun i => ¬ Rows A B u i) ∪ K.filter (Rows A B u))
      (J.filter (fun j => ¬ Cols A B u j) ∪ L.filter (Cols A B u)) := by
  constructor
  · intro i j e
    unfold swapRows at e
    split at e
    · exact b.sub _ _ e
    · exact a.sub _ _ e
  · intro i
    rw [swap_row, a.rows, b.rows]
    by_cases h : Rows A B u i <;> simp [h]
  · intro j
    rw [swap_col, a.cols, b.cols]
    by_cases h : Cols A B u j <;> simp [h]

/-- Switching from a deleted row against a perfect matching gives
a single new pair of holes, whose column was already deleted. -/
theorem switch_perfect (a : Legal G A I J) (b : Legal G B ∅ ∅) (hu : u ∈ I) :
    ∃ v ∈ J, Legal G (swapRows A B u) (I.erase u) (J.erase v) ∧
             Legal G (swapRows B A u) {u} {v} := by
  obtain ⟨hI,_⟩ := source_component a b hu
  have hr : Rows A B u u := .refl
  have hpos : I.filter (Rows A B u) = {u} := by
    ext i
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hI _ h.2 h.1, fun h => h.symm ▸ ⟨hu,hr⟩⟩
  have hneg : I.filter (fun i => ¬ Rows A B u i) = I.erase u := by
    ext i
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨fun he => h.2 (he ▸ hr),h.1⟩,
           fun h => ⟨h.2,fun he => h.1 (hI _ he h.2)⟩⟩
  have hB := swap_legal b a u
  simp only [rows_symm B A, cols_symm B A, filter_empty, empty_union, hpos] at hB
  obtain ⟨v,hv⟩ := card_eq_one.mp ((hole_count hB).symm.trans (card_singleton u))
  have hv' := Finset.ext_iff.mp hv
  simp only [mem_filter,mem_singleton] at hv'
  have hJ : J.filter (fun j => ¬ Cols A B u j) = J.erase v := by
    ext j
    simp only [mem_filter, mem_erase]
    rw [ne_eq, ← hv' j]
    tauto
  refine ⟨v, ((hv' v).mpr rfl).1, ?_, hv ▸ hB⟩
  simpa only [filter_empty,union_empty,hneg,hJ] using swap_legal a b u

/-- Four endpoints. The same switch either annihilates the first
pair of holes or trades the two missing rows. -/
theorem switch_near {w z : ι} (a : Legal G A {u} {v}) (b : Legal G B {w} {z}) :
    (Legal G (swapRows A B u) ∅ ∅ ∧ Legal G (swapRows B A u) {u,w} {v,z}) ∨
    (Legal G (swapRows A B u) {w} {v} ∧ Legal G (swapRows B A u) {u} {z}) := by
  have hr : Rows A B u u := .refl
  have hz : ¬ Cols A B u z :=
    fun c => (source_component a b (mem_singleton_self u)).2 _ c (mem_singleton_self _)
  have hA := swap_legal a b u
  have hB := swap_legal b a u
  simp only [rows_symm B A,cols_symm B A] at hB
  by_cases hw : Rows A B u w <;> by_cases hv : Cols A B u v <;>
    simp [filter_singleton,hr,hz,hw,hv] at hA hB
  · simpa using hole_count hA
  · exact Or.inr ⟨hA,hB⟩
  · left
    exact ⟨hA, by simpa only [pair_comm w u, pair_comm z v] using hB⟩
  · simpa using hole_count hA

end
end Dimer
end DiamondDimerizationEntropy
