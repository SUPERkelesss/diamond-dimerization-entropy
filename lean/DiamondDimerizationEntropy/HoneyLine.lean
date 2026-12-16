module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyLine.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetFock
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Finset
noncomputable section
variable {n : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Choices (n : ℕ) := Fin n → Bool
abbrev Move (n : ℕ) := Bool × Choices n

def pick (S : Mask n) (i : Fin n) : Bool := decide (i ∈ S)

def weight (a b : ℝ) (S : Mask n) (X : Choices n) : ℝ :=
  ∏ i, if i ∈ S then (if X i then b else a) else 1

def amount (s x y : Bool) : ℕ := (s && !x).toNat + y.toNat

variable [NeZero n]

def before (w : Move n) (i : Fin n) := if i = 0 then w.1 else w.2 (i-1)

def legal (S T : Mask n) (w : Move n) : Prop :=
  (∀ i, w.2 i = true → i ∈ S) ∧
  ∀ i, amount (pick S i) (w.2 i) (before w i) = (pick T i).toNat

def cyclic (S T : Mask n) (X : Choices n) : Prop :=
  (∀ i, X i = true → i ∈ S) ∧
  ∀ i, amount (pick S i) (X i) (X (i-1)) = (pick T i).toNat

instance (S T : Mask n) (w : Move n) : Decidable (legal S T w) := by
  unfold legal; infer_instance

instance (S T : Mask n) (X : Choices n) : Decidable (cyclic S T X) := by
  unfold cyclic; infer_instance

def row (a b : ℝ) : Matrix (Mask n) (Mask n) ℝ :=
  Matrix.of fun S T => ∑ w : Move n, if legal S T w then weight a b S w.2 else 0

def ringSum (a b : ℝ) (S T : Mask n) : ℝ :=
  ∑ X : Choices n, if cyclic S T X then weight a b S X else 0

def dest (X : Choices n) (i : Fin n) : Fin n := if X i then i+1 else i

def step (a b : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if i = j then (a:ℂ) else 0) + (if i+1 = j then (b:ℂ) else 0)

def eigen (a b : ℝ) (wave : Fin n → ℂ) (i : Fin n) : ℂ := a+b*wave i

omit [NeZero n] in
theorem weight_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S : Mask n) (X : Choices n) :
    0 ≤ weight a b S X := prod_nonneg fun _ _ => by positivity

theorem row_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S T : Mask n) :
    0 ≤ row a b S T := sum_nonneg fun _ _ => by split; exact weight_nn ha hb _ _; exact le_rfl

theorem ring_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (S T : Mask n) :
    ringSum a b S T ≤ row a b S T := by
  let f : Choices n → Move n := fun X => (X (0-1), X)
  have hh (X : Choices n) : cyclic S T X → legal S T (f X) := by
    rintro ⟨p,q⟩
    refine ⟨p,fun i => ?_⟩
    by_cases h : i = 0
    · subst i; exact q 0
    simpa [before,f,h] using q i
  let W := fun w : Move n => if legal S T w then weight a b S w.2 else 0
  have inj : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  apply le_trans (b := ∑ X, W (f X))
  · apply sum_le_sum
    intro X _
    by_cases h : cyclic S T X
    · simp only [W,hh X h,h,ite_true]; exact le_rfl
    rw [ite_eq_right h]
    unfold W; split
    · exact weight_nn ha hb _ _
    exact le_rfl
  rw [← sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => by
    unfold W; split; exact weight_nn ha hb _ _; exact le_rfl)
end

end DiamondDimerizationEntropy.Honey
