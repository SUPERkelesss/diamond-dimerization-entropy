module

public import DiamondDimerizationEntropy.TranslationLimit
public import DiamondDimerizationEntropy.Main
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Periodic boundary conditions with arbitrary translation sublattices.
The third coordinate counts pairs of layers for the hexagonal pattern
and individual layers for the cubic pattern.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 PhysicalBoxes ThermodynamicLimit Filter Topology
noncomputable section

/-- Every nonzero period eventually leaves any fixed cube. -/
def Expanding (L : ℕ → AddSubgroup Cell) :=
  ∀ r : ℕ, ∀ᶠ i in atTop, ∀ z ∈ cube 0 r, z ∈ L i → z = 0

/-- A concrete witness for the two geometric hypotheses. -/
theorem expanding_example :
    ∃ L : ℕ → AddSubgroup Cell, (∀ i, Finite (Cell ⧸ L i)) ∧ Expanding L := by
  refine ⟨fun i => (rect (i+1)).ker,?_,?_⟩
  · intro i
    exact Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange (rect (i+1))).injective
  intro r
  filter_upwards [eventually_ge_atTop (2*r)] with i hi
  intro z hz h
  exact rect_embedded (show 2*r < i+1 by omega) hz (by simp [mem_cube])
    ((AddMonoidHom.mem_ker.mp h).trans (map_zero _).symm)

variable {L : ℕ → AddSubgroup Cell}

theorem expanding_iff : Expanding L ↔ Large (fun i => QuotientAddGroup.mk' (L i)) := by
  constructor
  · intro h r
    filter_upwards [h (r+r)] with i hi
    intro x a y b e
    have m : x-y ∈ L i := by
      rw [← QuotientAddGroup.ker_mk' (L i),AddMonoidHom.mem_ker,map_sub,e,sub_self]
    apply sub_eq_zero.mp (hi _ _ m)
    simp only [Finset.mem_coe,mem_cube,abs_le,Prod.fst_zero,Prod.snd_zero,Prod.fst_sub,Prod.snd_sub] at a b ⊢
    omega
  intro h r
  filter_upwards [h r] with i hi
  intro z hz m
  have e : QuotientAddGroup.mk' (L i) z = 0 := by
    rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
    exact m
  exact hi hz (by simp [mem_cube]) (e.trans (map_zero _).symm)

/-- Expanding periods force the actual number of atoms to diverge. -/
theorem atom_growth (T : Type) [Finite T] [Nonempty T]
    [∀ i, Finite (Cell ⧸ L i)] (h : Expanding L) :
    Tendsto (fun i => Nat.card (Bool × (Cell ⧸ L i) × T)) atTop atTop := by
  classical
  let : Fintype T := Fintype.ofFinite _
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [expanding_iff.mp h n] with i hi
  let : Fintype (Cell ⧸ L i) := Fintype.ofFinite _
  have a : (2*n+1)^3 ≤ Fintype.card (Cell ⧸ L i) := by
    rw [← tile_card _ hi 0]
    exact Finset.card_le_univ _
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  have b : 2*n+1 ≤ (2*n+1)^3 := Nat.le_self_pow (by decide) _
  have g : Fintype.card (Cell ⧸ L i) ≤ Fintype.card (Cell ⧸ L i) * Fintype.card T :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  omega

variable {T : Type} (P : Pattern T)

/-- Periodic identification by L in the three coordinates of a full repeat. -/
def quotient (L : AddSubgroup Cell) : SimpleGraph (Bool × (Cell ⧸ L) × T) :=
  graphOf P (QuotientAddGroup.mk' L)

theorem quotient_limit [Fintype T] [DecidableEq T] [Nonempty T]
    [∀ i, Finite (Cell ⧸ L i)] (h : Expanding L) (d : Distinct P) :
    Tendsto (fun i => Real.log (D (quotient P (L i))) /
      (Nat.card (Bool × (Cell ⧸ L i) × T) : ℝ)) atTop (𝓝 (entropy P)) := by
  classical
  let : ∀ i, Fintype (Cell ⧸ L i) := fun i => Fintype.ofFinite _
  exact graph_limit P (expanding_iff.mp h) d

/-- Strict per-atom comparison for all sequences of growing periodic quotients.
The two lattices can use different shapes, sizes and shears. -/
theorem strict_quotient_entropy :
    ∃ s_h s_c : ℝ, s_h > s_c ∧
    ∀ (L K : ℕ → AddSubgroup Cell) [∀ i, Finite (Cell ⧸ L i)] [∀ i, Finite (Cell ⧸ K i)],
      Expanding L → Expanding K →
      Tendsto (fun i => Real.log (D (quotient ih (L i))) /
        (Nat.card (Bool × (Cell ⧸ L i) × Bool) : ℝ)) atTop (𝓝 s_h) ∧
      Tendsto (fun i => Real.log (D (quotient ic (K i))) /
        (Nat.card (Bool × (Cell ⧸ K i) × Unit) : ℝ)) atTop (𝓝 s_c) := by
  refine ⟨sIh,sIc,sIc_lt_sIh,?_⟩
  intro L K f g h k
  exact ⟨quotient_limit ih h ih_distinct,quotient_limit ic k ic_distinct⟩

end
end DiamondDimerizationEntropy.Translation
