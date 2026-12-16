module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsDiameter.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsDomain
public import DiamondDimerizationEntropy.GibbsExposure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset
noncomputable section

def gapSq (a b : Tilt) := ∑ i, (a i-b i)^2

private theorem gap_symm (a b : Tilt) : gapSq a b = gapSq b a :=
  sum_congr rfl fun _ _ => by ring

private theorem gap_coord (a b : Tilt) (i : Fin 4) : (a i-b i)^2 ≤ gapSq a b :=
  single_le_sum (f := fun j => (a j-b j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

private theorem gap_exposed (h a b : Tilt) (ha : a ∈ contacts h)
    (maximal : ∀ x ∈ contacts h, gapSq x b ≤ gapSq a b) :
    Exposed h a (fun i => 2*(a i-b i)) := by
  refine ⟨ha, fun x hx i => (gap_coord x a i).trans ?_⟩
  let l : Tilt := fun j => 2*(a j-b j)
  have e : gapSq x b = gapSq a b + gapSq x a + work l x - work l a := by
    simp only [gapSq, work, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold l
    ring
  change gapSq x a ≤ work l a - work l x
  linarith only [e, maximal x hx]

theorem diameter (h : Tilt) (u v : Tilt) (hu : u ∈ contacts h) (hv : v ∈ contacts h)
    (ne : u ≠ v) : ∃ (a b l : Tilt), Exposed h a l ∧ Exposed h b (-l) ∧ a ≠ b := by
  have hc : Continuous (fun p : Tilt × Tilt => gapSq p.1 p.2) :=
    continuous_finsetSum _ fun i _ => (((continuous_apply i).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_snd)).pow 2
  obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, hm⟩ := ((compact_contacts h).prod (compact_contacts h)).exists_isMaxOn
    ⟨(u,v),hu,hv⟩ hc.continuousOn
  refine ⟨a,b,_, gap_exposed h a b ha (fun x hx => hm (a := (x,b)) ⟨hx,hb⟩), ?_, ?_⟩
  · rw [show -(fun i => 2*(a i-b i) : Tilt) = fun i => 2*(b i-a i) by
      funext i
      rw [Pi.neg_apply]
      ring]
    apply gap_exposed h b a hb
    intro x hx
    rw [gap_symm x a, gap_symm b a]
    exact hm (a := (a,x)) ⟨ha,hx⟩
  · intro eq
    have bound : gapSq u v ≤ gapSq a b := hm (a := (u,v)) ⟨hu,hv⟩
    rw [eq, show gapSq b b = 0 by simp [gapSq]] at bound
    apply ne
    funext i
    nlinarith only [(gap_coord u v i).trans bound]

end
end DiamondDimerizationEntropy.PairGraph
