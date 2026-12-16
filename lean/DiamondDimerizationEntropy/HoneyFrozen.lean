module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyFrozen.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsSaturated
import DiamondDimerizationEntropy.GibbsProduct
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Real
noncomputable section

def Solid (D : Finset Cell) (X : Bits) :=
  Locked D X ∧ ∀ x ∈ D, X (src diamond 3 x,3) = false

instance solidDec (D : Finset Cell) (X : Bits) : Decidable (Solid D X) := by
  unfold Solid
  infer_instance

def solidSum (D : Finset Cell) (h : Tilt) :=
  ∑ X : Table diamond D, if Solid D X.val then exp (energy D h X.val) else 0

variable {B D : Finset Cell}

private def innerTable (sub : B ⊆ D) (X : Table diamond D) : Table diamond B := by
  refine ⟨clip B X.val,?_,fun e he => by simp [clip,he]⟩
  intro v hv
  have eq : row diamond (clip B X.val) v = row diamond X.val v := by
    funext i
    simp [row,clip,socket_mem diamond B hv i]
  rw [eq]
  exact X.property.1 v ((mem_nodes D v).mpr (sub ((mem_nodes B v).mp hv)))

private theorem innerEnergy (sub : B ⊆ D) (X : Table diamond D) (h : Tilt) :
    energy D h X.val ≤ ((D \ B).card:ℝ)*cost h + energy B h (innerTable sub X).val := by
  unfold energy
  rw [← sum_sdiff sub]
  apply add_le_add
  · refine (sum_le_sum (g := fun _ => cost h) fun x _ => ?_).trans_eq ?_
    · refine sum_le_sum fun i _ => ?_
      unfold flow
      cases X.val (x,i) <;> simp [le_abs_self]
    · rw [sum_const,nsmul_eq_mul]
  · apply le_of_eq
    refine sum_congr rfl fun x hx => sum_congr rfl fun i _ => ?_
    simp [innerTable,flow,clip,hx]

private theorem innerBound (sub : B ⊆ D) (cover : ∀ x ∈ B, src diamond 3 x ∈ D)
    (h : Tilt) : lockSum D h ≤ exp (((D \ B).card:ℝ)*cost h) *
      2^(edges diamond (D \ B)).card * solidSum B h := by
  let R := edges diamond (D \ B)
  let enc := fun X : Table diamond D =>
    ((fun _ : Unit => innerTable sub X),fun e : ↥R => X.val e.val)
  have inj : Function.Injective enc := by
    intro X Y eq
    apply Subtype.ext
    funext e
    by_cases hb : e ∈ edges diamond B
    · have z := congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst eq) ())) e
      simpa only [enc,innerTable,clip,hb,ite_true] using z
    by_cases hd : e ∈ edges diamond D
    · have hr : e ∈ R := by
        simp only [R,mem_edges,mem_sdiff] at hb hd ⊢
        tauto
      exact congrFun (congrArg Prod.snd eq) ⟨e,hr⟩
    exact (X.property.2 _ hd).trans (Y.property.2 _ hd).symm
  let W := fun Y : Table diamond B => if Solid B Y.val then exp (energy B h Y.val) else 0
  have nn (Y) : 0 ≤ W Y := by unfold W; split <;> positivity
  unfold lockSum solidSum
  have z := product_bound W
    (fun X : Table diamond D => if Locked D X.val then exp (energy D h X.val) else 0)
    enc inj (exp_pos (((D \ B).card:ℝ)*cost h)).le nn
  simp only [Fintype.card_unit,pow_one,Fintype.card_coe,Fintype.prod_unique] at z
  apply z
  intro X
  split
  next l =>
    have sl : Solid B (innerTable sub X).val := by
      constructor
      · intro x hx
        simp [innerTable,clip,hx,l x (sub hx)]
      · intro x hx
        simp [innerTable,clip,mem_edges,hx,l _ (cover x hx)]
    simp only [enc,W,sl,ite_true,← exp_add]
    exact exp_le_exp.mpr (innerEnergy sub X h)
  next => exact mul_nonneg (exp_pos _).le (nn _)

theorem solid_bound (h : Tilt) : ∃ C : ℝ, ∀ m : ℕ, lockSum (cube 0 (m+1)) h ≤
    exp (C*(2*(m:ℝ)+1)^2)*solidSum (cube 0 m) h := by
  refine ⟨26*(cost h+8*log 2),fun m => ?_⟩
  have sub := cube_mono 0 (Nat.le_succ m)
  let S := cube 0 (m+1) \ cube 0 m
  have area : (S.card:ℝ) ≤ 26*(2*(m:ℝ)+1)^2 := by
    unfold S
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),card_cube,card_cube]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have edge : ((edges diamond S).card:ℝ) ≤ 8*(S.card:ℝ) := by
    have p := darts_card diamond S
    simp only [darts,card_product,card_univ,Fintype.card_bool] at p
    exact_mod_cast (show (edges diamond S).card ≤ 8*S.card by omega)
  have l : 0 ≤ log 2 := log_nonneg (by norm_num)
  have c : 0 ≤ cost h := sum_nonneg fun _ _ => abs_nonneg _
  refine (innerBound sub (fun x hx => cube_step hx (src_mem diamond 3 x)) h).trans ?_
  apply mul_le_mul_of_nonneg_right
  · have ep (k : ℕ) : (2:ℝ)^k = exp (k*log 2) := by
      rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    rw [ep,← exp_add,exp_le_exp]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right edge l)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right area c,mul_le_mul_of_nonneg_right area l]
  · unfold solidSum
    exact sum_nonneg fun _ _ => by split <;> positivity

end
end DiamondDimerizationEntropy.PairGraph
