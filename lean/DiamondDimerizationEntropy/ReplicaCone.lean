module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaCone.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaVertex

/-! Closure of the two-copy transform under arbitrary stub weights,
joining two stubs, and summing out a stub. Neither the graph nor its
cycles need to be described to apply these operations. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset FourierVertex ColorVertex ClosedIce Complex
open scoped ComplexOrder
noncomputable section

variable {Ω ι : Type*} [Fintype Ω] (b : Ω → ι → Bool)

def moment (T : Ω → ℝ) (s : Finset ι) (l : ι → Fin 4) : ℂ :=
  ∑ x, ∑ y, (T x : ℂ) * T y * ∏ i ∈ s, basis (l i) (b x i) (b y i)

def Positive (T : Ω → ℝ) (s : Finset ι) := ∀ l, 0 ≤ moment b T s l

variable {b} {T : Ω → ℝ} {s : Finset ι} {i j : ι}

private def multiplier (f : Bool → ℝ) (k : Fin 4) :=
  if k = 0 then f false * f false
  else if k = 1 then f true * f true else f false * f true

private theorem scale (f : Bool → ℝ) (k : Fin 4) (x y : Bool) :
    (f x : ℂ) * f y * basis k x y = (multiplier f k : ℂ) * basis k x y := by
  fin_cases k <;> cases x <;> cases y <;>
    norm_num [multiplier, basis, other, sign] <;> ring

variable [DecidableEq ι]

theorem Positive.weight (h : Positive b T s) (hi : i ∈ s)
    (f : Bool → ℝ) (hf : ∀ u, 0 ≤ f u) :
    Positive b (fun x => T x * f (b x i)) s := by
  intro l
  have nn : 0 ≤ multiplier f (l i) := by
    unfold multiplier
    split_ifs <;> exact mul_nonneg (hf _) (hf _)
  convert mul_nonneg (zero_le_real.mpr nn) (h l) using 1
  unfold moment
  simp only [ofReal_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mul_prod_erase _ _ hi]
  rw [mul_mul_mul_comm (T x : ℂ) _ (T y : ℂ), mul_assoc,
    ← mul_assoc _ (basis _ _ _), scale]
  ring

private theorem off (x y : Bool) :
    basis 0 x y + basis 1 x y + basis 2 x y = 1 := by
  cases x <;> cases y <;> norm_num [basis, other, sign]

private theorem extra (T : Ω → ℝ) (s : Finset ι) (b : Ω → ι → Bool)
    (l : ι → Fin 4) (k : Fin 4) (hi : i ∈ s) :
    moment b T s (Function.update l i k) =
      ∑ x, ∑ y, (T x : ℂ) * T y * (basis k (b x i) (b y i) *
        ∏ p ∈ s.erase i, basis (l p) (b x p) (b y p)) := by
  unfold moment
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mul_prod_erase _ _ hi, Function.update_self]
  congr 2
  exact prod_congr rfl fun p hp => by rw [Function.update_of_ne (mem_erase.mp hp).1]

theorem Positive.forget (h : Positive b T s) (hi : i ∈ s) :
    Positive b T (s.erase i) := by
  intro l
  convert add_nonneg (add_nonneg (h (Function.update l i 0))
    (h (Function.update l i 1))) (h (Function.update l i 2)) using 1
  rw [extra _ _ _ _ _ hi, extra _ _ _ _ _ hi, extra _ _ _ _ _ hi]
  unfold moment
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mul_add, ← mul_add, ← add_mul, ← add_mul,off,one_mul]

theorem Positive.restrict (h : Positive b T s) {d : Finset ι} (hd : d ⊆ s) :
    Positive b T d := by
  have aux (u : Finset ι) : Positive b T (s \ u) := by
    induction u using Finset.induction_on with
    | empty => simpa using h
    | @insert a u _ ih =>
      rw [show s \ insert a u = (s \ u).erase a by ext; simp; tauto]
      by_cases ha : a ∈ s \ u
      · exact ih.forget ha
      rwa [erase_eq_of_notMem ha]
  have eq : s \ (s \ d) = d := by
    ext k
    simp only [mem_sdiff]
    have := @hd k
    tauto
  simpa only [eq] using aux (s \ d)

theorem Positive.join (h : Positive b T s) (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    Positive b (fun x => T x * cross (b x i) (b x j)) ((s.erase i).erase j) := by
  intro l
  let l' := fun k => Function.update (Function.update l j (dual k)) i k
  have n (k : Fin 4) : 0 ≤ factor k := by unfold factor; split <;> norm_num
  convert sum_nonneg (s := univ) (fun (k : Fin 4) _ =>
    mul_nonneg (zero_le_real.mpr (n k)) (h (l' k))) using 1
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  unfold moment
  simp only [ofReal_mul, mul_sum]
  rw [sum_comm (s := univ) (t := (univ : Finset Ω)) (f := fun (k : Fin 4) x =>
    ∑ y, (factor k : ℂ) * ((T x : ℂ) * T y * ∏ p ∈ s, basis (l' k p) (b x p) (b y p)))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_mul_mul_comm, wire,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  have eh : (∏ p ∈ s, basis (l' k p) (b x p) (b y p)) =
      basis k (b x i) (b y i) * (basis (dual k) (b x j) (b y j) *
        ∏ p ∈ (s.erase i).erase j, basis (l p) (b x p) (b y p)) := by
    rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ _ hj']
    simp only [l', Function.update_self, Function.update_of_ne ne.symm]
    congr 2
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hj0,hi0,_⟩ := And.imp_right mem_erase.mp (mem_erase.mp hp)
    rw [Function.update_of_ne hi0,Function.update_of_ne hj0]
  rw [eh]
  ring

def vertexWeight {N : Type*} [Fintype N] (side : N → Bool) (x : N → Ports) :=
  ∏ i, single (side i) (x i)

theorem independent {N : Type*} [Fintype N] [DecidableEq N] (side : N → Bool) :
    Positive (fun (x : N → Ports) (p : N × Fin 4) => x p.1 p.2)
      (vertexWeight side) univ := by
  intro l
  have hh := prod_nonneg (s := univ) (fun (u : N) _ => vertex (side u) (fun i => l (u,i)))
  let f (u : N) (x y : Ports) : ℂ :=
    (single (side u) x : ℂ) * single (side u) y * ∏ i, basis (l (u,i)) (x i) (y i)
  change 0 ≤ ∏ u, ∑ x, ∑ y, f u x y at hh
  rw [Fintype.prod_sum (fun u x => ∑ y, f u x y)] at hh
  simp_rw [fun x : N → Ports => Fintype.prod_sum (fun u y => f u (x u) y)] at hh
  unfold moment
  simpa only [f,vertexWeight,ofReal_prod, prod_mul_distrib,
    Fintype.prod_prod_type] using hh

end
end DiamondDimerizationEntropy.Replica
