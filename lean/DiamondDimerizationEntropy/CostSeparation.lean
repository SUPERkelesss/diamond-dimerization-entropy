module

/- Adapted from ice-residual-entropy/lean/IceEntropy/CostSeparation.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A continuous linear minorant with a prescribed norm bound.
The convex set need not contain the origin or be closed. -/

@[expose] public section
namespace DiamondDimerizationEntropy.CostSeparation
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (E × ℝ)} {C : ℝ}

private def cone (E : Type*) [NormedAddCommGroup E] (C : ℝ) : Set (E × ℝ) :=
  {z | z.2 < -C * ‖z.1‖}

private theorem convex_cone (hC : 0 ≤ C) : Convex ℝ (cone E C) := by
  intro x hx y hy a b ha hb hab
  change x.2 < -C * ‖x.1‖ at hx
  change y.2 < -C * ‖y.1‖ at hy
  change a*x.2 + b*y.2 < -C * ‖a • x.1 + b • y.1‖
  have h := norm_add_le (a • x.1) (b • y.1)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at h
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hC))
  rcases ha.eq_or_lt with h | h
  · subst a
    linarith [show b = 1 by linarith, mul_lt_mul_of_pos_left hy (show 0 < b by linarith)]
  · linarith only [mul_lt_mul_of_pos_left hx h, mul_le_mul_of_nonneg_left hy.le hb]

/-- Scaling an open cone eliminates the offset on its side of a separator. -/
private theorem nonpos {F : E × ℝ →L[ℝ] ℝ} {u : ℝ}
    (lt : ∀ z ∈ cone E C, F z < u) (z : E × ℝ) (hz : z ∈ cone E C) :
    F z ≤ 0 := by
  by_contra! hp
  let t := (|u|+1) / F z
  have ht : 0 < t := div_pos (by linarith [abs_nonneg u]) hp
  have hs : t • z ∈ cone E C := by
    change t*z.2 < -C * ‖t • z.1‖
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    change z.2 < -C * ‖z.1‖ at hz
    linarith only [mul_lt_mul_of_pos_left hz ht]
  have h := lt _ hs
  rw [map_smul,smul_eq_mul,show t * F z = |u|+1 by exact div_mul_cancel₀ _ hp.ne'] at h
  linarith [le_abs_self u]

theorem separate (hs : Convex ℝ S) (hC : 0 ≤ C)
    (bound : ∀ z ∈ S, -C * ‖z.1‖ ≤ z.2) :
    ∃ T : E →L[ℝ] ℝ, (∀ z ∈ S, T z.1 ≤ z.2) ∧ ∀ x, |T x| ≤ C * ‖x‖ := by
  rcases S.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · exact ⟨0,by simp [he],fun x => by simpa using mul_nonneg hC (norm_nonneg x)⟩
  have op : IsOpen (cone E C) :=
    isOpen_lt continuous_snd (continuous_const.mul continuous_fst.norm)
  have dis : Disjoint (cone E C) S := Set.disjoint_left.mpr
    fun y hy hys => (bound y hys).not_gt hy
  obtain ⟨F,u,lt,le⟩ := geometric_hahn_banach_open (convex_cone hC) op hs dis
  let m := F (0,1)
  have splitF (x : E) (t : ℝ) : F (x,t) = F (x,0) + t*m := by
    have he : (x,t) = (x,(0 : ℝ)) + t • ((0 : E),(1 : ℝ)) := by ext <;> simp
    rw [he,map_add,map_smul,smul_eq_mul]
  have hm : 0 < m := by
    have hl := (lt (z.1,-C * ‖z.1‖ - 1) (by
      change -C * ‖z.1‖ - 1 < -C * ‖z.1‖
      linarith)).trans_le (le z hz)
    rw [splitF,← Prod.eta z,splitF z.1 z.2] at hl
    by_contra! hn
    linarith only [hl,mul_le_mul_of_nonpos_right
      (show -C * ‖z.1‖ - 1 ≤ z.2 by linarith [bound z hz]) hn]
  have hu : 0 ≤ u := by
    by_contra! hn
    have ht : u/m < 0 := div_neg_of_neg_of_pos hn hm
    have h := lt (0,u/m) (by simp [cone,ht])
    rw [splitF,show ((0 : E),(0 : ℝ)) = 0 by rfl,map_zero,zero_add,div_mul_cancel₀ _ hm.ne'] at h
    exact lt_irrefl _ h
  let T : E →L[ℝ] ℝ := (-m⁻¹) • (F.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have eq (x : E) (t : ℝ) : F (x,t) = (t - T x)*m := by
    rw [splitF]
    change F (x,0) + t*m = (t - -m⁻¹ * F (x,0))*m
    rw [sub_mul,mul_right_comm,neg_mul,inv_mul_cancel₀ hm.ne']
    ring
  have lower (x : E) : -(C * ‖x‖) ≤ T x := by
    by_contra! hn
    obtain ⟨t,ht,ht'⟩ := exists_between hn
    rw [← neg_mul] at ht'
    have h := nonpos lt (x,t) ht'
    rw [eq] at h
    exact h.not_gt (mul_pos (sub_pos.mpr ht) hm)
  refine ⟨T,?_,?_⟩
  · rintro ⟨x,t⟩ h
    have h' := hu.trans (le _ h)
    rw [eq] at h'
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h' hm)
  · intro x
    have h := lower (-x)
    rw [map_neg,norm_neg] at h
    exact abs_le.mpr ⟨lower x,neg_le_neg_iff.mp h⟩

end
end DiamondDimerizationEntropy.CostSeparation
