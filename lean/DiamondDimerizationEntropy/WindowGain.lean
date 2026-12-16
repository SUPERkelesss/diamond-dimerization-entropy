module

public import DiamondDimerizationEntropy.TileTest

/-!
Choose one frequent exterior before taking any means. The amplification
constant depends only on the fixed finite prism, its field, and the
size of a putative discrepancy.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Finset Real
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {L Y E : Type} [Fintype L] [Fintype Y] [DecidableEq E] [DecidableEq Y]
  [Fintype E] [Nonempty E] (W : Window L Y E)
  {Ω A X I : Type} [Fintype Ω] [Fintype A] [Fintype X] [Fintype I]
  [DecidableEq A] [DecidableEq X] [Nonempty X] [Nonempty Ω]
  {u v : A → X} {n : ℕ} {ε : ℝ}

omit [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq A] in
theorem frequent (P : Dist A) (r : A → L) :
    ∃ e : E, (1:ℝ)/Fintype.card E ≤ P.avg (fun a => W.flag e (r a)) := by
  let q := fun e => P.avg (fun a => W.flag e (r a))
  have h : ∑ e, q e = 1 := by
    unfold q
    rw [← P.sum univ (fun e a => W.flag e (r a))]
    simp [Window.flag]
  obtain ⟨e,_,he⟩ := exists_max_image univ q univ_nonempty
  refine ⟨e,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have k := sum_le_card_nsmul univ q (q e) he
  rw [h,card_univ,nsmul_eq_mul,mul_comm] at k
  exact k

def Selected (P : Dist A) (r : A → L) (f : Y → ℝ) (ε : ℝ) (e : E) : Prop :=
  (1:ℝ)/Fintype.card E ≤ P.avg (fun a => W.flag e (r a)) ∧
    (W.mass e f)^2 * ((1:ℝ)/Fintype.card E)^2 ≤
      Window.price L Y * P.avg (fun a => f (W.mask (r a))^2) + ε

/-- A lower bound uniform in the size and the number of slabs. -/
theorem window_gain (f : Y → ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω A X I : Type} [Fintype Ω] [Fintype A] [Fintype X] [Fintype I]
      [DecidableEq A] [DecidableEq X] [Nonempty X] [Nonempty Ω]
      {u v : A → X} {n : ℕ} (C : Code Ω A X u v n) (R : Tiling u v W I)
      {c : ℝ}, ‖counts u v‖ ≤ exp c →
      (2 * log (Fintype.card Ω) + ((n:ℝ)+1) * Fintype.card I * δ >
        2 * log (Fintype.card X) + 2*((n:ℝ)+1)*c) →
      ∃ i e, Selected W C.law (R.read i) f ε e := by
  obtain ⟨B,hb,b⟩ := Tiling.local_bound W f
  obtain ⟨t,ht,hs,hg⟩ := small he hb
  refine ⟨_,hg,?_⟩
  intro Ω A X I _ _ _ _ _ _ _ _ u v n C R c norm gap
  choose e h using fun i => frequent W C.law (R.read i)
  by_contra! no
  have lower (i : I) : ε ≤ (C.law.dup u).avg (R.localScore e f i) := by
    have a := no i (e i)
    have z : Window.price L Y * C.law.avg (fun a => f (W.mask (R.read i a))^2) + ε <
        (W.mass (e i) f)^2 * ((1:ℝ)/Fintype.card E)^2 :=
      lt_of_not_ge (fun k => a ⟨h i,k⟩)
    refine le_trans ?_ (W.expected (e i) f C.law u (R.read i))
    have m := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (h i) 2) (sq_nonneg (W.mass (e i) f))
    linarith only [m,z]
  have bd (i : I) (z : A × A) : |R.localScore e f i z| ≤ B := b _ _
  have g := C.gain univ _ ht hs bd lower
    (R.tiles e f _ _ ht (fun i z => (factor_bound ht hs (bd i z)).2)) norm
  rw [card_univ] at g
  exact gap.not_ge g

end
end DiamondDimerizationEntropy.FiniteLaw
