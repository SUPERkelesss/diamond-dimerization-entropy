module

/- Adapted from ice-residual-entropy/lean/IceEntropy/AffineMinorant.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Affine lower approximations at arbitrary points of a closed convex
domain, including points on its relative boundary. -/

@[expose] public section
namespace DiamondDimerizationEntropy.AffineMinorant
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {L : E → ℝ} {x : E} {ε : ℝ}

theorem of_closed (hs : IsClosed S) (hc : LowerSemicontinuousOn L S)
    (hv : ConvexOn ℝ S L) (hx : x ∈ S) (he : 0 < ε) :
    ∃ l : E →L[ℝ] ℝ, ∃ c : ℝ, (∀ y ∈ S, l y + c ≤ L y) ∧ L x < l x + c + ε := by
  have closed := (lowerSemicontinuousOn_iff_isClosed_epigraph hs).mp hc
  have out : (x,L x - ε) ∉ {p : E × ℝ | p.1 ∈ S ∧ L p.1 ≤ p.2} :=
    fun h => (sub_lt_self (L x) he).not_ge h.2
  obtain ⟨F,a,low,high⟩ := geometric_hahn_banach_point_closed hv.convex_epigraph closed out
  let m := F (0,1)
  have splitF (y : E) (t : ℝ) : F (y,t) = F (y,0) + t*m := by
    have e : (y,t) = (y,(0:ℝ)) + t • ((0:E),(1:ℝ)) := by ext <;> simp
    rw [e,map_add,map_smul,smul_eq_mul]
  have hm : 0 < m := by
    have lt := low.trans (high (x,L x) ⟨hx,le_rfl⟩)
    rw [splitF,splitF x (L x)] at lt
    by_contra! h
    linarith only [lt,mul_nonpos_of_nonneg_of_nonpos he.le h]
  let l : E →L[ℝ] ℝ := (-m⁻¹) • (F.comp (ContinuousLinearMap.inl ℝ E ℝ))
  have eq (y : E) (t : ℝ) : F (y,t) = (t - l y)*m := by
    rw [splitF]
    change F (y,0) + t*m = (t - -m⁻¹ * F (y,0))*m
    rw [sub_mul,mul_right_comm,neg_mul,inv_mul_cancel₀ hm.ne']
    ring
  refine ⟨l,a/m,?_,?_⟩
  · intro y hy
    have hy' := high (y,L y) ⟨hy,le_rfl⟩
    rw [eq] at hy'
    linarith only [(div_lt_iff₀ hm).mpr hy']
  · rw [eq] at low
    linarith only [(lt_div_iff₀ hm).mpr low]

theorem exists_minorant (hs : IsCompact S) (hc : ContinuousOn L S)
    (hv : ConvexOn ℝ S L) (hx : x ∈ S) (he : 0 < ε) :
    ∃ l : E →L[ℝ] ℝ, ∃ c : ℝ, (∀ y ∈ S, l y + c ≤ L y) ∧ L x < l x + c + ε :=
  of_closed hs.isClosed hc.lowerSemicontinuousOn hv hx he

end DiamondDimerizationEntropy.AffineMinorant
