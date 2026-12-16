module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowCut.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowDivergence
public import DiamondDimerizationEntropy.FlowOwner
public import DiamondDimerizationEntropy.FlowHall
import Mathlib.Tactic.Ring

/-! Feasibility with prescribed lower and upper bounds on arbitrary finite
networks. The proof derives the real result by replicated Hall matchings. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset Filter Topology
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (l r : E → V)

def incidence (S : Finset V) (e : E) : ℝ :=
  (if l e ∈ S then 1 else 0) - (if r e ∈ S then 1 else 0)

def edgeMax (lo hi : E → ℝ) (S : Finset V) (e : E) : ℝ :=
  if l e ∈ S ∧ r e ∉ S then hi e else if r e ∈ S ∧ l e ∉ S then -lo e else 0

def test (b : V → ℝ) (lo hi : E → ℝ) (S : Finset V) :=
  (∑ e, edgeMax l r lo hi S e) - ∑ v ∈ S, b v

def Fits (b : V → ℝ) (lo hi f : E → ℝ) := lo ≤ f ∧ f ≤ hi ∧ div l r f = b

variable {b : V → ℝ} {lo hi f : E → ℝ}

omit [Fintype V] in
theorem divergence_sum (f : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, div l r f v = ∑ e, incidence l r S e * f e := by
  unfold div
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib,sum_ite_eq,sum_ite_eq]
  simp only [incidence,sub_mul,ite_mul,one_mul,zero_mul]

omit [Fintype V] in
theorem test_split (b : V → ℝ) (lo hi f : E → ℝ) (S : Finset V) :
    test l r b lo hi S =
      (∑ e, (edgeMax l r lo hi S e - incidence l r S e * f e)) +
      ∑ v ∈ S, (div l r f v - b v) := by
  rw [sum_sub_distrib,sum_sub_distrib,divergence_sum,test]
  ring

omit [Fintype V] [Fintype E] in
theorem edge_margin {δ : ℝ} {e : E} (hl : lo e + δ ≤ f e) (hh : f e + δ ≤ hi e)
    (S : Finset V) : δ * |incidence l r S e| ≤
      edgeMax l r lo hi S e - incidence l r S e * f e := by
  by_cases a : l e ∈ S <;> by_cases c : r e ∈ S <;>
    simp [edgeMax,incidence,a,c] <;> linarith

omit [Fintype V] in
theorem Fits.nonnegative (h : Fits l r b lo hi f) (S : Finset V) :
    0 ≤ test l r b lo hi S := by
  rw [test_split l r _ _ _ f,h.2.2]
  simp only [sub_self,sum_const_zero,add_zero]
  refine sum_nonneg fun e _ => ?_
  simpa only [zero_mul] using edge_margin l r (e := e) (δ := 0) (f := f) (lo := lo) (hi := hi)
    (by simpa using h.1 e) (by simpa using h.2.1 e) S

omit [Fintype V] in
theorem reduce_test (b : V → ℝ) (lo hi : E → ℝ) (S : Finset V) :
    test l r b lo hi S = cut l r (b-div l r lo) (hi-lo) S := by
  simp only [test,cut,Pi.sub_apply,sum_sub_distrib,divergence_sum]
  rw [sub_sub_eq_add_sub,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  by_cases a : l e ∈ S <;> by_cases c : r e ∈ S <;>
    simp [edgeMax,incidence,a,c]

theorem fractional (d : V → ℝ) (c : E → ℝ) (hc : 0 ≤ c)
    (bal : ∑ v, d v = ∑ e, c e) (h : quota l r d c) :
    ∃ x : E → ℝ, 0 ≤ x ∧ x ≤ c ∧ receive l r c x = d := by
  have hd : 0 ≤ d := h.nonneg l r hc bal
  apply quota_limit l r hc bal
  intro s hs
  obtain ⟨f,i,k⟩ := slots l r _ _ (scaled_quota l r hd h hs)
  exact owner l r _ _ f i k

theorem requirements (hb : ∑ v, b v = 0) (t : ∀ S, 0 ≤ test l r b lo hi S) :
    (∑ v, need r (b-div l r lo) (hi-lo) v = ∑ e, (hi-lo) e) ∧
      quota l r (need r (b-div l r lo) (hi-lo)) (hi-lo) := by
  refine ⟨total_need r _ _ ?_,(quota_iff_cut l r _ _).mpr fun S => ?_⟩
  · simp only [Pi.sub_apply,sum_sub_distrib,hb,total_div_zero,sub_zero]
  · rw [← reduce_test]
    exact t S

omit [Fintype V] in
theorem restore {x : E → ℝ} (hl : 0 ≤ x) (hu : x ≤ hi-lo)
    (e : receive l r (hi-lo) x = need r (b-div l r lo) (hi-lo)) :
    Fits l r b lo hi (x+lo) := by
  refine ⟨fun e => le_add_of_nonneg_left (hl e),fun e => le_sub_iff_add_le.mp (hu e),?_⟩
  rw [div_add,(receive_iff_div l r _ _ x).mp e,sub_add_cancel]

theorem feasible (hl : lo ≤ hi) (hb : ∑ v, b v = 0) :
    (∃ f, Fits l r b lo hi f) ↔ ∀ S, 0 ≤ test l r b lo hi S := by
  refine ⟨fun ⟨_,h⟩ => h.nonnegative l r,fun t => ?_⟩
  obtain ⟨balance,quota⟩ := requirements l r hb t
  obtain ⟨x,a,b,e⟩ := fractional l r _ _ (fun e => sub_nonneg.mpr (hl e)) balance quota
  exact ⟨_,restore l r a b e⟩

end

end DiamondDimerizationEntropy.FlowHall
