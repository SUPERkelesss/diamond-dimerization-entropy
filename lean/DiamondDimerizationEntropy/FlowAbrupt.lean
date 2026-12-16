module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowAbrupt.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowSplice
import Mathlib.Tactic.Linarith

/-! Two cutoffs. A sharp switch gives an area bound, after which the
gradual switch only has to be tested on cuts of controlled perimeter. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

def ind (D : Finset V) (x : V) : ℝ := if x ∈ D then 1 else 0

def between (I O : Finset V) : Finset E :=
  univ.filter fun e => l e ∉ I ∧ l e ∈ O

def pin (I O : Finset V) (f g : E → ℝ) (c : ℝ) (e : E) :=
  if l e ∈ I then f e else if l e ∈ O then c else g e

variable {I O : Finset V} {h f g : E → ℝ} {b : V → ℝ} {c δ : ℝ}
  {u v : V → ℝ}

omit [Fintype V] in
theorem ind_delta (I : Finset V) (e : E) {a : ℝ} (ha : |a| ≤ c) :
    |(ind I (r e)-ind I (l e))*a| ≤ if e ∈ border l r I then c else 0 := by
  by_cases x : l e ∈ I <;> by_cases y : r e ∈ I <;> simp [ind,x,y,ha]

omit [Fintype V] in
theorem sharp_error (dh : div l r h = b) (df : div l r f = b) (dg : div l r g = b)
    (hf : ∀ e, |f e - h e| ≤ c) (hg : ∀ e, |g e - h e| ≤ c)
    (I O S : Finset V) :
    -residual l r b (mix l h f g (ind I) (fun p => 1-ind O p)) S ≤
      ((border l r I).card + ((border l r O).card:ℝ))*c := by
  unfold residual
  rw [mix_error l r _ _ S dh df dg]
  have count (X : Finset V) :
      ((border l r X).card : ℝ) * c =
        ∑ e, if e ∈ border l r X then c else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  rw [add_mul,count,count,← sum_add_distrib,← sum_neg_distrib]
  refine sum_le_sum fun e _ => ?_
  have a := ind_delta l r I e (hf e)
  have d := ind_delta l r O e (hg e)
  rw [show 1 - ind O (r e) - (1 - ind O (l e)) = -(ind O (r e)-ind O (l e)) by ring,neg_mul]
  split
  · rw [neg_add,neg_neg]
    exact add_le_add ((neg_le_abs _).trans a) ((le_abs_self _).trans d)
  · rw [neg_zero]
    exact add_nonneg ((abs_nonneg _).trans a) ((abs_nonneg _).trans d)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem pin_mono (I O : Finset V) (f g : E → ℝ) (hc : 0 ≤ c) :
    pin l I O f g 0 ≤ pin l I O f g c := by
  intro e
  unfold pin
  split_ifs <;> first | exact le_rfl | exact hc

omit [Fintype V] [DecidableEq E] in
theorem pin_free {e : E} (f g : E → ℝ) (c : ℝ) (he : e ∈ between l I O) :
    pin l I O f g c e = c := by
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
  simp [pin,h₁,h₂]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem pin_mix (hl : 0 ≤ h) (hh : ∀ e, h e ≤ c) (fl : 0 ≤ f) (fh : ∀ e, f e ≤ c)
    (gl : 0 ≤ g) (gh : ∀ e, g e ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v ≤ 1)
    (inI : ∀ x ∈ I, u x = 1) (outO : ∀ x ∉ O, v x = 1) :
    pin l I O f g 0 ≤ mix l h f g u v ∧ mix l h f g u v ≤ pin l I O f g c := by
  have bx := mix_box l (c := fun _ => c) hl hh fl fh gl gh hu hv huv
  suffices ∀ e, pin l I O f g 0 e ≤ mix l h f g u v e ∧
      mix l h f g u v e ≤ pin l I O f g c e from ⟨fun e => (this e).1,fun e => (this e).2⟩
  intro e
  have le : u (l e) + v (l e) ≤ 1 := huv _
  have u0 : 0 ≤ u (l e) := hu _
  have v0 : 0 ≤ v (l e) := hv _
  by_cases i : l e ∈ I
  · have hi := inI _ i
    have vv : v (l e) = 0 := by linarith
    simp [pin,i,mix,hi,vv]
  by_cases o : l e ∈ O
  · simp only [pin,i,o,ite_false,ite_true]
    exact ⟨bx.1 e,bx.2 e⟩
  have ho := outO _ o
  have uu : u (l e) = 0 := by linarith
  simp [pin,i,o,mix,ho,uu]

end

end DiamondDimerizationEntropy.FlowHall
