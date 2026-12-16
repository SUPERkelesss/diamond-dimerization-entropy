module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsCompression.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsSkew
public import DiamondDimerizationEntropy.GibbsProduct
import Mathlib.Tactic.Linarith

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

private theorem compress_energy (D B : Finset Cell) (sub : B ⊆ D) (h : Tilt) (X : Bits) :
    energy D h X ≤ ((D.card:ℝ)-B.card)*cost h + energy B h X := by
  unfold energy
  rw [← sum_sdiff sub]
  apply add_le_add_left
  refine (sum_le_sum (g := fun _ => cost h) fun x _ => ?_).trans_eq ?_
  · refine sum_le_sum fun i _ => ?_
    unfold flow
    cases X (x,i) <;> simp [le_abs_self]
  · rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]

private theorem simple_log {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]
    (f : X → ℝ) (g : Y → ℝ) (e : X → (Unit → Y) × (J → Bool))
    (inj : Function.Injective e) (C : ℝ) (step : ∀ x, f x ≤ C + g ((e x).1 ()))
    (px : 0 < ∑ x, Real.exp (f x)) (py : 0 < ∑ y, Real.exp (g y)) :
    Real.log (∑ x, Real.exp (f x)) ≤ Real.log (∑ y, Real.exp (g y)) + C +
      Fintype.card J * Real.log 2 := by
  have wt (x : X) : Real.exp (f x) ≤ Real.exp C * ∏ i, Real.exp (g ((e x).1 i)) := by
    simpa [Real.exp_add] using Real.exp_le_exp.mpr (step x)
  have bound := product_bound (fun y => Real.exp (g y)) (fun x => Real.exp (f x)) e inj
    (Real.exp_pos C).le (fun _ => (Real.exp_pos _).le) wt
  simp only [Fintype.card_unit,pow_one] at bound
  rw [← Real.exp_le_exp,Real.exp_log px,Real.exp_add,Real.exp_add,Real.exp_log py,
    Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact bound.trans_eq (by ac_rfl)

theorem compress (D B T : Finset Cell) (sub : B ⊆ D) (h k : Tilt)
    (F : Table diamond D → Table diamond T)
    (recover : ∀ X Y, F X = F Y → (∀ x ∈ B, ∀ i, X.val (x,i) = Y.val (x,i)))
    (equal : ∀ X, energy T k (F X).val = energy B h X.val) :
    freeLog D h ≤ freeLog T k + ((D.card:ℝ)-B.card)*cost h +
      (((edges diamond D).card:ℝ)-4*B.card)*Real.log 2 := by
  let R := edges diamond D \ (B ×ˢ (univ : Finset (Fin 4)))
  have inc : B ×ˢ (univ : Finset (Fin 4)) ⊆ edges diamond D :=
    fun e he => (mem_edges diamond D e).mpr (.inl (sub (mem_product.mp he).1))
  have size : (R.card : ℝ) = ((edges diamond D).card:ℝ)-4*B.card := by
    rw [show R = edges diamond D \ (B ×ˢ (univ : Finset (Fin 4))) from rfl,
      card_sdiff_of_subset inc,Nat.cast_sub (card_le_card inc),card_product,card_univ,
      Fintype.card_fin,Nat.mul_comm,Nat.cast_mul,Nat.cast_ofNat]
  let enc := fun X : Table diamond D =>
    ((fun _ : Unit => F X),fun e : ↥R => X.val e.val)
  have inj : Function.Injective enc := by
    intro X Y he
    apply Subtype.ext
    funext e
    by_cases hb : e.1 ∈ B
    · exact recover X Y (congrFun (congrArg Prod.fst he) ()) e.1 hb e.2
    by_cases hd : e ∈ edges diamond D
    · have hr : e ∈ R := mem_sdiff.mpr ⟨hd,fun h => hb (mem_product.mp h).1⟩
      exact congrFun (congrArg Prod.snd he) ⟨e,hr⟩
    exact (X.property.2 _ hd).trans (Y.property.2 _ hd).symm
  let C := ((D.card:ℝ)-B.card)*cost h
  have step (X : Table diamond D) : energy D h X.val ≤ C + energy T k (F X).val := by
    rw [equal]
    exact compress_energy D B sub h X.val
  have result := simple_log (fun X : Table diamond D => energy D h X.val)
    (fun Y : Table diamond T => energy T k Y.val) enc inj C step
    (part_pos diamond D h) (part_pos diamond T k)
  rw [Fintype.card_coe,size] at result
  exact result

end DiamondDimerizationEntropy.PairGraph
