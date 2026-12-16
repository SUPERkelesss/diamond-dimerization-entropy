module

public import DiamondDimerizationEntropy.Switch
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# The weighted cut inequality

Optional rows encode free stub bits. One part of the bipartition uses
direct occupancy, the other uses its complement. All column holes are
fixed. The proof switches the alternating component of a missing row
without ever dividing by a possibly zero state weight.
-/

@[expose] public section

namespace DiamondDimerizationEntropy
namespace Dimer

open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {G A B : Mask ι} {I J K L : Finset ι}
variable {u v w z : ι}

variable {O : Finset ι}

/-- Rows in O are optional. Columns outside J must be covered. -/
def PortState (G : Mask ι) (O J : Finset ι) (A : Mask ι) : Prop :=
  ∃ I ⊆ O, Legal G A I J

def sector (G : Mask ι) (O J : Finset ι) (u v : ι) (s t : ℕ) : Finset (Mask ι) :=
  univ.filter (fun A => PortState G O J A ∧ row A u = s ∧ row A v = t)

@[simp] theorem mem_sector {s t : ℕ} :
    A ∈ sector G O J u v s t ↔ PortState G O J A ∧ row A u = s ∧ row A v = t := by
  simp [sector]

theorem PortState.swap (ha : PortState G O J A) (hb : PortState G O J B) (u : ι) :
    PortState G O J (swapRows A B u) := by
  obtain ⟨I,hi,a⟩ := ha
  obtain ⟨K,hk,b⟩ := hb
  have eq : J.filter (fun j => ¬ Cols A B u j) ∪ J.filter (Cols A B u) = J := by
    ext j
    simp only [mem_union,mem_filter]
    tauto
  have h := swap_legal a b u
  rw [eq] at h
  refine ⟨_,?_,h⟩
  exact union_subset (Subset.trans (filter_subset _ _) hi) (Subset.trans (filter_subset _ _) hk)

theorem map_ports (huv : u ≠ v) :
    Set.MapsTo (exchange u)
      (↑(sector G O J u v 0 0 ×ˢ sector G O J u v 1 1) : Set (Mask ι × Mask ι))
      (↑(sector G O J u v 1 0 ×ˢ sector G O J u v 0 1) : Set (Mask ι × Mask ι)) := by
  rintro ⟨A,B⟩ h
  simp only [mem_coe,mem_product,mem_sector] at h
  obtain ⟨⟨ha,hau,hav⟩,hb,hbu,hbv⟩ := h
  have hsa := ha.swap hb u
  have hsb := hb.swap ha u
  obtain ⟨I,_,a⟩ := ha
  obtain ⟨K,_,b⟩ := hb
  have hu : u ∈ I := by by_contra hx; simp [a.rows,hx] at hau
  have hv : v ∈ I := by by_contra hx; simp [a.rows,hx] at hav
  have hr : Rows A B u u := .refl
  have hs : ¬Rows A B u v := fun h => huv ((source_component a b hu).1 v h hv).symm
  simp only [mem_coe,mem_product,mem_sector,exchange]
  refine ⟨⟨hsa,?_,?_⟩, hsb,?_,?_⟩ <;>
    simp [swap_row, rows_symm B A,hr,hs,hau,hav,hbu,hbv]

def weight (w : ι → ι → ℝ) (A : Mask ι) : ℝ :=
  ∏ i, ∏ j, if A i j then w i j else 1

theorem weight_nn {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (A : Mask ι) :
    0 ≤ weight w A := by
  exact prod_nonneg fun i _ => prod_nonneg fun j _ => by
    split
    · exact hw i j
    · exact zero_le_one

theorem weight_exchange (w : ι → ι → ℝ) (u : ι) (P : Mask ι × Mask ι) :
    weight w (exchange u P).1 * weight w (exchange u P).2 = weight w P.1 * weight w P.2 := by
  rcases P with ⟨A,B⟩
  simp only [weight, exchange, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  by_cases h : Rows A B u i <;> simp [swapRows,rows_symm B A,h,mul_comm]

def sectorZ (G : Mask ι) (O J : Finset ι) (u v : ι) (w : ι → ι → ℝ) (s t : ℕ) :=
  ∑ A ∈ sector G O J u v s t, weight w A

theorem port_negative (huv : u ≠ v) (G : Mask ι) (O J : Finset ι)
    {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    sectorZ G O J u v w 0 0 * sectorZ G O J u v w 1 1 ≤
    sectorZ G O J u v w 1 0 * sectorZ G O J u v w 0 1 := by
  let src := sector G O J u v 0 0 ×ˢ sector G O J u v 1 1
  let dst := sector G O J u v 1 0 ×ˢ sector G O J u v 0 1
  let wt (P : Mask ι × Mask ι) := weight w P.1 * weight w P.2
  have hs : src.image (exchange u) ⊆ dst := by
    intro P hp
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hp
    exact map_ports huv hQ
  have hm : ∑ P ∈ src.image (exchange u), wt P ≤ ∑ P ∈ dst, wt P :=
    sum_le_sum_of_subset_of_nonneg hs fun P _ _ => mul_nonneg (weight_nn hw _) (weight_nn hw _)
  rw [sum_image (exchange_twice u).injective.injOn] at hm
  simp only [wt, weight_exchange] at hm
  simpa only [src,dst,sectorZ,sum_product,sum_mul_sum] using hm

/-- Eliminate the price for one join. The uniform lower bound can
be the infimum. This formulation also covers zero entries and
infima approached only at infinite price. -/
theorem price_eliminate {a b c d m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hprod : a*d ≤ b*c)
    (h : ∀ t : ℝ, m ≤ a*Real.exp (-t) + b + c + d*Real.exp t) :
    m ≤ 2*(b+c) := by
  by_contra! hm
  let x := m - (b+c)
  have hx : 0 < x := by unfold x; linarith
  have hx2 : 4*a*d < x^2 := by
    have h₁ : 4*a*d ≤ (b+c)^2 := by nlinarith [sq_nonneg (b-c)]
    have h₂ : b+c < x := by unfold x; linarith
    exact h₁.trans_lt (by nlinarith)
  have hpoly (s : ℝ) (hs : 0 < s) : x*s ≤ a+d*s^2 := by
    have he := h (Real.log s)
    rw [Real.exp_neg, Real.exp_log hs] at he
    have ht := mul_le_mul_of_nonneg_right he hs.le
    rw [add_mul,add_mul,add_mul, mul_assoc a, inv_mul_cancel₀ hs.ne'] at ht
    unfold x
    linarith
  rcases hd.eq_or_lt with he|he
  · subst d
    have ht := hpoly ((a+1)/x) (by positivity)
    rw [zero_mul, add_zero, mul_div_cancel₀ _ hx.ne'] at ht
    linarith
  · have ht := hpoly (x/(2*d)) (by positivity)
    field_simp at ht
    linarith

theorem sectorZ_nn {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (G : Mask ι) (O J : Finset ι) (u v : ι) (s t : ℕ) : 0 ≤ sectorZ G O J u v w s t :=
  sum_nonneg fun A _ => weight_nn hw A

theorem priced_join_lower (huv : u ≠ v) (G : Mask ι) (O J : Finset ι)
    {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) {m : ℝ}
    (h : ∀ t : ℝ, m ≤ sectorZ G O J u v w 0 0 * Real.exp (-t)
      + sectorZ G O J u v w 1 0 + sectorZ G O J u v w 0 1
      + sectorZ G O J u v w 1 1 * Real.exp t) :
    m ≤ 2*(sectorZ G O J u v w 1 0 + sectorZ G O J u v w 0 1) :=
  price_eliminate (sectorZ_nn hw _ _ _ _ _ _ _) (sectorZ_nn hw _ _ _ _ _ _ _)
    (sectorZ_nn hw _ _ _ _ _ _ _) (sectorZ_nn hw _ _ _ _ _ _ _)
    (port_negative huv G O J hw) h

end
end Dimer
end DiamondDimerizationEntropy
