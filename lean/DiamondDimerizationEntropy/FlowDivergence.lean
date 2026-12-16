module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowDivergence.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowQuota
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (l r : E → V)

def div (x : E → ℝ) (v : V) :=
  ∑ e, ((if l e = v then x e else 0) - (if r e = v then x e else 0))

def need (b : V → ℝ) (c : E → ℝ) (v : V) :=
  b v + ∑ e, if r e = v then c e else 0

def cut (b : V → ℝ) (c : E → ℝ) (S : Finset V) :=
  (∑ e, if l e ∈ S ∧ r e ∉ S then c e else 0) - ∑ v ∈ S, b v

omit [Fintype V] in
theorem receive_iff_div (b : V → ℝ) (c x : E → ℝ) :
    receive l r c x = need r b c ↔ div l r x = b := by
  rw [funext_iff,funext_iff]
  refine forall_congr' fun v => ?_
  have eq : receive l r c x v = div l r x v + ∑ e, if r e = v then c e else 0 := by
    rw [receive,div,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [eq,need,add_left_inj]

theorem total_need (b : V → ℝ) (c : E → ℝ) (hb : ∑ v, b v = 0) :
    ∑ v, need r b c v = ∑ e, c e := by
  unfold need
  rw [sum_add_distrib,hb,zero_add,sum_comm]
  simp

omit [Fintype V] in
theorem quota_iff_cut (b : V → ℝ) (c : E → ℝ) :
    quota l r (need r b c) c ↔ ∀ S, 0 ≤ cut l r b c S := by
  unfold quota need cut
  refine forall_congr' fun S => ?_
  rw [sum_add_distrib,sum_comm (s := S),sub_nonneg,← le_sub_iff_add_le,← sum_sub_distrib]
  apply iff_of_eq
  apply congrArg (fun t : ℝ => ∑ v ∈ S, b v ≤ t)
  refine sum_congr rfl fun e _ => ?_
  by_cases hl : l e ∈ S <;> by_cases hr : r e ∈ S <;> simp [hl,hr]

omit [Fintype V] in
theorem div_add (x y : E → ℝ) : div l r (x+y) = div l r x + div l r y := by
  funext v
  rw [Pi.add_apply,div,div,div,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [Pi.add_apply]
  split_ifs <;> ring

omit [Fintype V] in
theorem div_sub (x y : E → ℝ) : div l r (x-y) = div l r x - div l r y := by
  funext v
  rw [Pi.sub_apply,div,div,div,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [Pi.sub_apply]
  split_ifs <;> ring

theorem total_div_zero (x : E → ℝ) : ∑ v, div l r x v = 0 := by
  unfold div
  rw [sum_comm]
  simp [sum_sub_distrib]

end
end DiamondDimerizationEntropy.FlowHall
