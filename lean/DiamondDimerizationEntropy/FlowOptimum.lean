module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowOptimum.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowRound
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Integral optimization, derived from feasibility by fixing the
saturated coordinates of a maximizing fractional flow. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset Filter Topology Set
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (l r : E → V) (b : V → ℝ)

def divergence : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := div l r
  map_add' := div_add l r
  map_smul' := by
    intro c x
    funext v
    simp only [div, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

omit [Fintype V] in
theorem compact_flows : IsCompact {x | Fits l r b 0 1 x} := by
  have c : Continuous (div l r) := (divergence l r).continuous_of_finiteDimensional
  have e : {x | Fits l r b 0 1 x} =
      Icc (0 : E → ℝ) 1 ∩ {x | div l r x = b} := by
    ext x
    simp [Fits,and_assoc]
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq c continuous_const)

private theorem pinned {x : E → ℝ} (h : Fits l r b 0 1 x)
    (bi : ∀ v, ∃ z : ℤ, b v = z) :
    ∃ y, Fits l r b 0 1 y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
      ∀ i, x i = 0 ∨ x i = 1 → y i = x i := by
  let a := fun i => if x i = 1 then (1:ℝ) else 0
  let c := fun i => if x i = 0 then (0:ℝ) else 1
  have ai (i : E) : ∃ z : ℤ, a i = z := by
    unfold a
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have ci (i : E) : ∃ z : ℤ, c i = z := by
    unfold c
    split
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
  have hx : Fits l r b a c x := by
    refine ⟨fun i => ?_,fun i => ?_,h.2.2⟩
    · unfold a
      split
      · exact le_of_eq (Eq.symm ‹_›)
      · exact h.1 i
    · unfold c
      split
      · exact le_of_eq ‹_›
      · exact h.2.1 i
  obtain ⟨y,hy,yi⟩ := rounding l r b a c bi ai ci hx
  have low (i : E) : 0 ≤ y i := le_trans (by unfold a; split <;> norm_num) (hy.1 i)
  have high (i : E) : y i ≤ 1 := (hy.2.1 i).trans (by unfold c; split <;> norm_num)
  refine ⟨y,⟨low,high,hy.2.2⟩,fun i => ?_,fun i hi => ?_⟩
  · obtain ⟨z,hz⟩ := yi i
    have t : 0 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 1 := hz ▸ And.intro (low i) (high i)
    have w : 0 ≤ z ∧ z ≤ 1 := by exact_mod_cast t
    rw [hz]
    rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl <;> simp
  rcases hi with z|o
  · rw [z]
    exact le_antisymm ((hy.2.1 i).trans (by simp [c,z])) (low i)
  · rw [o]
    exact le_antisymm (high i) ((show 1 ≤ a i from by simp [a,o]).trans (hy.1 i))

/-- Every linear functional is at least as large on some integral
flow as on the given feasible fractional flow. -/
theorem maximize {f : E → ℝ} (h : Fits l r b 0 1 f)
    (bi : ∀ v, ∃ z : ℤ, b v = z) (L : (E → ℝ) →ₗ[ℝ] ℝ) :
    ∃ y, Fits l r b 0 1 y ∧ (∀ i, y i = 0 ∨ y i = 1) ∧ L f ≤ L y := by
  obtain ⟨x,hx,max⟩ := (compact_flows l r b).exists_isMaxOn ⟨f,h⟩
    L.continuous_of_finiteDimensional.continuousOn
  change Fits l r b 0 1 x at hx
  obtain ⟨y,hy,yi,pin⟩ := pinned l r b hx bi
  let g := fun t : ℝ => x + t • (x-y)
  have inside : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, g t i ∈ Icc (0:ℝ) 1 := by
    rw [eventually_all]
    intro i
    by_cases e : x i = 0 ∨ x i = 1
    · exact .of_forall fun t => by
        simp only [g,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,pin i e,sub_self,smul_zero,add_zero]
        exact ⟨hx.1 i,hx.2.1 i⟩
    have hi : g 0 i ∈ Ioo (0:ℝ) 1 := by
      simp only [g,zero_smul,add_zero]
      exact ⟨lt_of_le_of_ne (hx.1 i) (Ne.symm (not_or.mp e).1),
        lt_of_le_of_ne (hx.2.1 i) (not_or.mp e).2⟩
    have c : Continuous (fun t => g t i) := by unfold g; fun_prop
    exact ((c.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (isOpen_Ioo.mem_nhds hi)).mono fun _ ht => Ioo_subset_Icc_self ht
  obtain ⟨t,ht,pos⟩ := (inside.and self_mem_nhdsWithin).exists
  have dg : divergence l r (g t) = b := by
    have dx : divergence l r x = b := hx.2.2
    have dy : divergence l r y = b := hy.2.2
    rw [show g t = x + t • (x-y) from rfl,map_add,map_smul,map_sub,dx,dy,sub_self,smul_zero,add_zero]
  have hg : Fits l r b 0 1 (g t) := ⟨fun i => (ht i).1,fun i => (ht i).2,dg⟩
  have le : L (g t) ≤ L x := max hg
  simp only [g,map_add,map_smul,map_sub,smul_eq_mul,add_le_iff_nonpos_right] at le
  exact ⟨y,hy,yi,(max h).trans (sub_nonpos.mp (nonpos_of_mul_nonpos_right le pos))⟩

end
end DiamondDimerizationEntropy.FlowHall
