module

public import DiamondDimerizationEntropy.TiledReadings

/-! Independently penalizing all disjoint prisms is admissible in the
norm bound, even though the original matching law is not a product. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw.Tiling
open Finset Real
noncomputable section
variable {A X L Y E I : Type} {u v : A → X} {W : Window L Y E}
  (R : Tiling u v W I)
  [Fintype A] [Fintype L] [Fintype Y] [DecidableEq E] [DecidableEq Y] [DecidableEq X]

theorem one_tile (i : I) (e : E) (f : Y → ℝ)
    {w : A × A → ℝ} (nn : ∀ z, 0 ≤ w z)
    (zero : ∀ z, u z.1 ≠ u z.2 → w z = 0)
    (keep : R.Preserves i w) :
    ∑ z, w z * W.score e f (R.see i z) ≤ 0 := by
  classical
  let m := fun p => ∑ z ∈ R.fiber i p, w z
  have hn (p) : 0 ≤ m p := sum_nonneg fun z _ => nn z
  rw [R.expand i zero]
  refine le_trans (b := ∑ p ∈ W.joint e, m p * W.score e f p)
    (sum_le_sum_of_subset_of_nonpos (subset_univ _) ?_) ?_
  · intro p _ hp
    by_cases h : W.mask p.1 = W.mask p.2
    · exact mul_nonpos_of_nonneg_of_nonpos (hn p) (W.off_joint e f h hp)
    have no : R.fiber i p = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨a,b⟩ := (mem_filter.mp hz).2
      apply h
      rw [← b]
      exact (R.aligned _ _).mp a i
    rw [no,sum_empty,zero_mul]
  rcases (W.joint e).eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  have eq (p : L × L) (hp : p ∈ W.joint e) : m p = m q := R.eq_weight keep hp hq
  refine le_trans (le_of_eq ?_)
    (mul_nonpos_of_nonneg_of_nonpos (hn q) (W.joint_bound e f))
  rw [mul_sum]
  exact sum_congr rfl fun p hp => by rw [eq p hp]

def localScore (e : I → E) (f : Y → ℝ) (i : I) (z : A × A) :=
  W.score (e i) f (R.see i z)

omit [DecidableEq Y] in
theorem local_bound [Fintype E] (W : Window L Y E) (f : Y → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ e p, |W.score e f p| ≤ B := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun t : E × L × L => |W.score t.1 f t.2|)).bddAbove
  exact ⟨max b 0,le_max_right _ _,fun e p => le_max_of_le_left (h ⟨(e,p),rfl⟩)⟩

theorem tiles (e : I → E) (f : Y → ℝ) (s : Finset I) (t : ℝ) (ht : 0 < t)
    (pos : ∀ i z, 0 < 1 + t*R.localScore e f i z)
    (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ z, paired u v a z * ∏ i ∈ s, (1+t*R.localScore e f i z)) ≤ ∑ z, paired u v a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let w := fun z => paired u v a z * ∏ j ∈ s, (1+t*R.localScore e f j z)
    have nn (z) : 0 ≤ w z := by
      refine mul_nonneg ?_ (prod_nonneg fun j _ => (pos j z).le)
      unfold paired
      split; exact mul_nonneg (ha _) (ha _); exact le_rfl
    have zero (z : A × A) (h : u z.1 ≠ u z.2) : w z = 0 := by simp [w,paired,h]
    have keep : R.Preserves i w := by
      intro z y h
      have ha' : u z.1 = u z.2 := h.1
      have hb' : u y.1 = u y.2 := h.2.1
      unfold w
      rw [paired,paired,ite_eq_left ha',ite_eq_left hb',h.2.2.1,h.2.2.2.1]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [localScore,localScore,h.2.2.2.2 j (fun eq => hi (eq ▸ hj))]
    have step : (∑ z, w z * R.localScore e f i z) ≤ 0 :=
      R.one_tile i (e i) f nn zero keep
    have eq (z) : paired u v a z * ∏ j ∈ insert i s, (1+t*R.localScore e f j z) =
        w z + t*(w z*R.localScore e f i z) := by
      rw [prod_insert hi]
      unfold w; ring
    simp_rw [eq]
    rw [sum_add_distrib,← mul_sum]
    exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le step)) ih

end
end DiamondDimerizationEntropy.FiniteLaw.Tiling
