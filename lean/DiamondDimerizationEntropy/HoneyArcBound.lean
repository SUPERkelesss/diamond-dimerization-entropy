module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyArcBound.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyArcValue
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Real Set intervalIntegral

def Supports (a b c s : ℝ) := ∀ d : ℝ, value a b c + (d-c)*s ≤ value a b d

variable {a b c s t : ℝ}

private theorem secant (hs : Supports a b c s) (ht : t ∈ Icc 0 (1/2)) (d : ℝ)
    (left : ∀ x ∈ Icc 0 t, height a b d x - height a b c x ≤ 0)
    (right : ∀ x ∈ Icc t (1/2), height a b d x - height a b c x ≤ d-c) :
    (d-c)*s ≤ (d-c)*(1-2*t) := by
  have i : Continuous (fun x => height a b d x - height a b c x) := (height_cont a b d).sub (height_cont a b c)
  have l := integral_mono_on (μ := MeasureTheory.volume) ht.1 (i.intervalIntegrable _ _) intervalIntegrable_const left
  have r := integral_mono_on (μ := MeasureTheory.volume) ht.2 (i.intervalIntegrable _ _) intervalIntegrable_const right
  have u := add_le_add l r
  rw [integral_add_adjacent_intervals (i.intervalIntegrable _ _) (i.intervalIntegrable _ _),
    integral_sub ((height_cont a b d).intervalIntegrable _ _)
      ((height_cont a b c).intervalIntegrable _ _),integral_const,integral_const,
      smul_eq_mul,smul_eq_mul] at u
  have h := hs d
  unfold value at h
  linarith only [u,h]

theorem Supports.upper (hs : Supports a b c s) (ha : 0<a) (hb : 0<b)
    (ht : t ∈ Set.Icc 0 (1/2)) (h : Real.exp c < amp a b t) : s ≤ 1-2*t := by
  let d := log (amp a b t)
  have e : exp d = amp a b t := exp_log ((exp_pos c).trans h)
  have hd : c < d := exp_lt_exp.mp (e.symm ▸ h)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  apply secant hs ht
  · intro x hx
    have le := (amp_anti ha hb).antitoneOn ⟨hx.1,hx.2.trans ht.2⟩ ht hx.2
    rw [height,height,e,max_eq_right le,max_eq_right (h.le.trans le),sub_self]
  · intro x hx
    have le := (amp_anti ha hb).antitoneOn ht ⟨ht.1.trans hx.1,hx.2⟩ hx.1
    rw [height,max_eq_left (le.trans_eq e.symm),log_exp]
    exact sub_le_sub le_rfl ((log_exp c).symm.le.trans
      (log_le_log (exp_pos c) (le_max_left _ _)))

theorem Supports.lower (hs : Supports a b c s) (ha : 0<a) (hb : 0<b)
    (ht : t ∈ Set.Icc 0 (1/2)) (h : amp a b t < Real.exp c) : 1-2*t ≤ s := by
  obtain ⟨u,hu,hu'⟩ := exists_between h
  let d := log u
  have e : exp d = u := exp_log ((amp_nonneg _ _ _).trans_lt hu)
  have hd : d < c := exp_lt_exp.mp (e.trans_lt hu')
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hd)
  rw [← neg_sub d c,neg_mul,neg_mul,neg_le_neg_iff]
  apply secant hs ht
  · intro x _
    exact sub_nonpos.mpr (log_le_log ((exp_pos d).trans_le (le_max_left _ _))
      (max_le_max (exp_le_exp.mpr hd.le) le_rfl))
  · intro x hx
    have le := (amp_anti ha hb).antitoneOn ht ⟨ht.1.trans hx.1,hx.2⟩ hx.1
    rw [height,height,max_eq_left ((le.trans hu.le).trans_eq e.symm),
      max_eq_left (le.trans h.le),log_exp,log_exp]

/-- At a crossing, the supporting slope is the fraction of the circle
where the constant branch is active. This also handles the endpoints. -/
theorem Supports.at_crossing (hs : Supports a b c s) (ha : 0 < a) (hb : 0 < b)
    (bs : s ∈ Icc 0 1) {z : ℝ} (bz : z ∈ Icc 0 1)
    (e : amp a b ((1-z)/2) = exp c) : s = z := by
  let u := (1-z)/2
  let v := (1-(s+z)/2)/2
  have hu : u ∈ Icc (0:ℝ) (1/2) := by
    unfold u; constructor <;> linarith [bz.1,bz.2]
  have hv : v ∈ Icc (0:ℝ) (1/2) := by
    unfold v; constructor <;> linarith [bs.1,bs.2,bz.1,bz.2]
  rcases lt_trichotomy s z with lt | eq | gt
  · have h := hs.lower ha hb hv ((amp_anti ha hb hu hv
      (by unfold u v; linarith)).trans_eq e)
    unfold v at h
    linarith
  · exact eq
  have h := hs.upper ha hb hv (e.symm.trans_lt (amp_anti ha hb hv hu
    (by unfold v; linarith)))
  unfold v at h
  linarith

theorem Supports.unique (hs : Supports a b c s) (ht : Supports a b c t)
    (ha : 0 < a) (hb : 0 < b) (bs : s ∈ Icc 0 1) (bt : t ∈ Icc 0 1) : s = t := by
  wlog lt : s < t generalizing s t
  · rcases lt_or_eq_of_le (le_of_not_gt lt) with h | h
    · exact (this ht hs bt bs h).symm
    exact h.symm
  let z := (s+t)/2
  have bz : z ∈ Icc (0:ℝ) 1 := by
    unfold z; constructor <;> linarith [bs.1,bt.2]
  have u : (1-z)/2 ∈ Icc (0:ℝ) (1/2) := by constructor <;> linarith [bz.1,bz.2]
  rcases lt_trichotomy (amp a b ((1-z)/2)) (exp c) with l | e | r
  · have h := hs.lower ha hb u l
    unfold z at h
    linarith
  · exact (hs.at_crossing ha hb bs bz e).trans (ht.at_crossing ha hb bt bz e).symm
  have h := ht.upper ha hb u r
  unfold z at h
  linarith

end DiamondDimerizationEntropy.Honey
