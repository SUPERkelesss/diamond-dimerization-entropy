module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaVertex.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ClosedIce

/-! The two-copy Fourier transform at a free four-port vertex.
A label fixes both bits to zero or to one, sums the two disagreements,
or takes their difference times i. The latter phase compensates the
minus sign in the two-point correlation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset FourierVertex ColorVertex Complex
open scoped ComplexOrder
noncomputable section

def other (k : Fin 4) (x : Bool) : Bool := if k < 2 then x else !x

def sign (k : Fin 4) (x : Bool) : ℤ :=
  if k = 0 then (if x then 0 else 1)
  else if k = 1 then (if x then 1 else 0)
  else if k = 2 then 1 else if x then 1 else -1

def basis (k : Fin 4) (x y : Bool) : ℂ :=
  if other k x = y then (if k = 3 then I else 1) * (sign k x : ℂ) else 0

private def active (t : Fin 4 → Fin 4) := univ.filter fun i => t i = 3

private def mate (t : Fin 4 → Fin 4) (x : Ports) : Ports :=
  fun i => other (t i) (x i)

private def coeff (s : Bool) (t : Fin 4 → Fin 4) (x : Ports) : ℤ :=
  if (univ.filter fun i => x i).card = demand s ∧
    (univ.filter fun i => mate t x i).card = demand s then ∏ i, sign (t i) (x i) else 0

set_option maxHeartbeats 5000000 in
private theorem table (s : Bool) : ∀ t : Fin 4 → Fin 4,
    let c := ∑ x : Ports, coeff s t x
    let a := (active t).card
    c = 0 ∨ (a = 2 ∧ c ≤ 0) ∨ ((a = 0 ∨ a = 4) ∧ 0 ≤ c) := by
  cases s <;> decide +kernel

private theorem coefficient (s : Bool) (t : Fin 4 → Fin 4) (x : Ports) :
    ∑ y : Ports, (single s x : ℂ) * single s y * ∏ i, basis (t i) (x i) (y i) =
      I ^ (active t).card * (coeff s t x : ℂ) := by
  rw [sum_eq_single (mate t x)]
  · have h (i : Fin 4) : basis (t i) (x i) (mate t x i) =
        (if t i = 3 then I else 1) * (sign (t i) (x i) : ℂ) := by
      simp [basis,mate]
    simp_rw [h]
    rw [prod_mul_distrib, ← prod_filter (fun i => t i = 3) (fun _ => I),prod_const]
    by_cases a : (univ.filter fun i => x i).card = demand s
    · by_cases b : (univ.filter fun i => mate t x i).card = demand s <;>
        simp [single, coeff, a, b, active]
    · simp [single, coeff, a]
  · intro y _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (show basis (t i) (x i) (y i) = 0 from
      ite_eq_right (Ne.symm hi)),mul_zero]
  · simp

theorem vertex (s : Bool) (t : Fin 4 → Fin 4) :
    0 ≤ ∑ x : Ports, ∑ y : Ports,
      (single s x : ℂ) * single s y * ∏ i, basis (t i) (x i) (y i) := by
  simp_rw [coefficient, ← mul_sum, ← Int.cast_sum]
  rcases table s t with h | ⟨a,h⟩ | ⟨a|a,h⟩
  · simp [h]
  · rw [a,I_sq, neg_one_mul]
    exact neg_nonneg.mpr (by exact_mod_cast h)
  · rw [a,pow_zero,one_mul]
    exact_mod_cast h
  · have e : I ^ 4 = 1 := by rw [show 4 = 2*2 by rfl, pow_mul,I_sq,neg_sq,one_pow]
    rw [a,e,one_mul]
    exact_mod_cast h

def cross (x y : Bool) : ℝ := if x = y then 0 else 1

def dual (k : Fin 4) : Fin 4 := if k = 0 then 1 else if k = 1 then 0 else k

def factor (k : Fin 4) : ℝ := if k < 2 then 1 else 1/2

theorem wire (x y u v : Bool) :
    (cross x u : ℂ) * cross y v =
    ∑ k : Fin 4, (factor k : ℂ) * basis k x y * basis (dual k) u v := by
  cases x <;> cases y <;> cases u <;> cases v <;>
    norm_num [Fin.sum_univ_four, factor, basis, dual, other, sign, cross, I_mul_I] <;>
    ring_nf <;> norm_num [I_sq]

theorem difference (x y : Bool) :
    basis 3 x y = I * ((x.toNat : ℂ) - y.toNat) := by
  cases x <;> cases y <;> norm_num [basis,other,sign]

end
end DiamondDimerizationEntropy.Replica
