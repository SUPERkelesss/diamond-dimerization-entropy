module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReserveMix.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.AngularDomination
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Abel

/-! A finite convex mixture with a remainder absorbed by a single
active reserve. No disjointness of the active indices is needed. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ReserveMix
open AngularDomination Finset
noncomputable section

abbrev Point := ℝ × ℝ

variable {ι : Type*} [Fintype ι] {L : Point → ℝ} {D β : ℝ}
    {x y r : Point} {w : ι → ℝ} {z : ι → Point}

theorem jensen (cost : Cost L D) (hx : x ∈ AngularCorner.triangle) (hy : y ∈ AngularCorner.triangle)
    (hb : 0 ≤ β) (hw : ∀ i, 0 ≤ w i) (hs : β + ∑ i, w i ≤ 1)
    (hz : ∀ i, z i ∈ AngularCorner.triangle) :
    let x' := x + β • (y-x) + ∑ i, w i • (z i-x)
    x' ∈ AngularCorner.triangle ∧ L x' - L x ≤ β*(L y-L x) + ∑ i, w i * (L (z i)-L x) := by
  intro x'
  let W : Option (Option ι) → ℝ := fun i =>
    i.elim (1-(β+∑ j, w j)) (fun j => j.elim β w)
  let Z : Option (Option ι) → Point := fun i => i.elim x (fun j => j.elim y z)
  have w0 : ∀ i ∈ univ, 0 ≤ W i := by
    rintro (_|(_|j)) _
    · exact sub_nonneg.mpr hs
    · exact hb
    · exact hw j
  have w1 : ∑ i, W i = 1 := by
    rw [Fintype.sum_option,Fintype.sum_option]
    exact sub_add_cancel 1 _
  have zm : ∀ i ∈ univ, Z i ∈ AngularCorner.triangle := by
    rintro (_|(_|j)) _
    · exact hx
    · exact hy
    · exact hz j
  have eq : ∑ i, W i • Z i = x' := by
    simp only [Fintype.sum_option,W,Z,Option.elim_none,Option.elim_some,x',
      sub_smul,one_smul,add_smul,smul_sub,Finset.sum_sub_distrib,Finset.sum_smul]
    abel
  have h := cost.convex.map_sum_le w0 w1 zm
  rw [eq] at h
  refine ⟨eq ▸ cost.convex.1.sum_mem w0 w1 zm,?_⟩
  simp only [Fintype.sum_option,W,Z,Option.elim_none,Option.elim_some,smul_eq_mul] at h
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith only [h]

theorem mix (cost : Cost L D) (hD : 0 ≤ D)
    (hx : x ∈ AngularCorner.triangle) (hy : y ∈ AngularCorner.triangle)
    (hb : 0 ≤ β) (hw : ∀ i, 0 ≤ w i) (hs : β + ∑ i, w i ≤ 1)
    (hz : ∀ i, z i ∈ AngularCorner.triangle) (active : ι → Prop) [DecidablePred active]
    (hr : r = 0 ∨ ∃ i, active i ∧ 0 < w i ∧ z i + (w i)⁻¹ • r ∈ AngularCorner.triangle) :
    let x' := x + β • (y-x) + (∑ i, w i • (z i-x)) + r
    x' ∈ AngularCorner.triangle ∧ L x' - L x ≤ β*(L y-L x) +
      ∑ i, w i * (L (z i)-L x + (if active i then D else 0)) := by
  classical
  intro x'
  have repair : ∃ Z : ι → Point, (∀ i, Z i ∈ AngularCorner.triangle) ∧
      (∀ i, L (Z i) - L (z i) ≤ if active i then D else 0) ∧
      ∑ i, w i • (Z i-x) = (∑ i, w i • (z i-x)) + r := by
    rcases hr with rfl | ⟨k,hk,hp,hm⟩
    · exact ⟨z,hz,fun i => by split <;> simp [hD],by simp⟩
    let Z := fun i => if k = i then z i + (w i)⁻¹ • r else z i
    refine ⟨Z,?_,?_,?_⟩
    · intro i
      by_cases e : k = i
      · subst i
        simpa only [Z,ite_true] using hm
      · simpa only [Z,ite_eq_right e] using hz i
    · intro i
      by_cases e : k = i
      · subst i
        simpa [Z,hk] using cost.oscillation _ hm _ (hz k)
      · simp only [Z,ite_eq_right e,sub_self]
        split <;> simp [hD]
    · have eq (i : ι) : w i • (Z i-x) = w i • (z i-x) + if k = i then r else 0 := by
        by_cases e : k = i
        · subst i
          simp only [Z,ite_true,add_sub_right_comm,smul_add,smul_inv_smul₀ hp.ne']
        · simp [Z,e]
      simp_rw [eq]
      rw [Finset.sum_add_distrib]
      simp
  obtain ⟨Z,hZ,le,eq⟩ := repair
  have h := jensen cost hx hy hb hw hs hZ
  dsimp only at h
  rw [eq,← add_assoc] at h
  refine ⟨h.1,h.2.trans (add_le_add_right ?_ _)⟩
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by linarith [le i]) (hw i)

end
end DiamondDimerizationEntropy.ReserveMix
