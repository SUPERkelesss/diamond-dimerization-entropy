module

public import DiamondDimerizationEntropy.PrismBorder
public import DiamondDimerizationEntropy.DimerCenter
@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Blocks OpenRouting
open PairGraph (domain Tilt)
noncomputable section
variable {H W P u v : ℕ} {c η δ : ℝ} {σ : ℕ → Bool} {A : Rows} {χ : Raw → ℝ}

variable {R T d b k : ℕ} {p : Raw} {C r : ℝ}

open PairGraph (bulkP entropy)
open scoped BigOperators
variable {U : Rows} {B F : ℕ → Raw → Tilt} {g : Raw → ℝ} {G : ℝ}

theorem reward_compare (a : Valid σ H W A) (a' : Valid σ P W U)
    (hh : 0 < H) (hp : 0 < P) (hr : 0 ≤ r) (hG : 0 ≤ G)
    (hg : ∀ p, |g p| ≤ G)
    (h : ∀ p ∈ square W, Deep W b p → |bottom A p - bottom U p| ≤ r) :
    reward W g A ≤ reward W g U + W*(W:ℝ)*(G*r) + 4*b*W*(2*G) := by
  refine sum_deep (b:=b) (r:=G*r) (C:=2*G) (by positivity) ?_ ?_
  · intro p m d
    rw [← sub_le_iff_le_add',← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (hg _) (h _ m d) (abs_nonneg _) hG
  intro p m
  have q : |bottom A p - bottom U p| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (bottom_bound a hh m) (bottom_bound a' hp m)).trans
      (by norm_num))
  have z : g p * (bottom A p - bottom U p) ≤ G*2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (hg _) q (abs_nonneg _) hG
  linarith only [z,mul_nonneg hG hr]

theorem mix_center_le {a : Tilt} (ha : a ∈ domain) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    charge (PairGraph.mix (1-r) r a (fun _ => 1/4)) ≤ charge a := by
  have z := PairGraph.entropy_mix ha center_mem (sub_nonneg.mpr hr') hr (by ring)
  rw [PairGraph.entropy_center] at z
  unfold charge
  linarith only [z,mul_le_mul_of_nonneg_left (PairGraph.entropy_max ha) hr]

def lifted (σ : ℕ → Bool) (H W : ℕ) (A : Rows) (χ : Raw → ℝ) : Rows :=
  wrapRows H W (cut σ H A χ)

theorem clip_mean (avg : Averaged σ T R d A B)
    (t : Trim (R*width d) u v (1-r) η χ)
    (avg' : Averaged σ T R d (lifted σ (T*width d) (R*width d) A χ) F)
    (hk : k < T*width d) (hp : p ∈ square (R*width d)) (h : Deep (R*width d) (v+2*d) p) :
    F k p = PairGraph.mix (1-r) r (B k p) (fun _ => 1/4) := by
  obtain ⟨i,x,rfl,rfl⟩ := cover_tile σ hk hp
  rw [avg'.mean,avg.mean]
  funext j
  rw [expect_apply,PairGraph.mix,expect_apply,mul_expect,
    ← expect_const (tile_ne d) (r*(1/4)),← expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  rw [lifted,on_square (level_lt i y) (pos_mem σ i y),cut_on t (tile_deep σ i x y h),shrink]
  ring

theorem clip_score (a : Valid σ (T*width d) (R*width d) A) (avg : Averaged σ T R d A B)
    (hw : 0 < R*width d) (hh : 0 < T*width d) (hu : 0 < u)
    (hr : 0 < r) (hr' : r ≤ 1) (t : Trim (R*width d) u v (1-r) η χ)
    (he : 0 ≤ η) (bound : 2*(T*width d:ℕ)*η ≤ r/4)
    (hG : 0 ≤ G) (hg : ∀ p, |g p| ≤ G) :
    ∃ U F, Torus σ (T*width d) (R*width d) U ∧ Averaged σ T R d U F ∧
      score (T*width d) (R*width d) g A (penalty B) ≤
        score (T*width d) (R*width d) g U (penalty F) +
        (R*width d:ℕ)*(R*width d:ℕ)*(G*r) +
        4*(v+2*d:ℕ)*(R*width d:ℕ)*(2*G+(T*width d:ℕ)*bulkP 0) := by
  let W := R*width d
  let H := T*width d
  let U := lifted σ H W A χ
  have q : Torus σ H W U := upper_clip a hw hu hr hr' t he bound
  obtain ⟨F,af⟩ := has_average σ T R d U
  refine ⟨U,F,q,af,?_⟩
  have z := q.valid W
  have co : total H W (penalty F) ≤ total H W (penalty B) +
      H*(4*(v+2*d:ℕ)*W*bulkP 0) := by
    refine cost_deep (b:=v+2*d) bulk_nonneg ?_ ?_
    · intro k hk p hp h
      unfold penalty
      rw [clip_mean avg t af hk hp h]
      exact mix_center_le (avg.mem a hk hp) hr.le hr'
    intro k hk p hp
    exact (charge_bounds (af.mem z hk hp)).2.trans
      (le_add_of_nonneg_left (charge_bounds (avg.mem a hk hp)).1)
  have rwrd := reward_compare (b:=v+2*d) a z hh hh hr.le hG hg (by
    intro p hp h
    rw [bottom,bottom,show U 0 p = cut σ H A χ 0 p from on_square hh hp,
      cut_on t (deep_weaken (by omega : v ≤ v+2*d) h),shrink]
    rw [show (A 0 p true 3-1/4)-(1/4+(1-r)*(A 0 p true 3-1/4)-1/4) =
      r*bottom A p by rw [bottom]; ring,abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (bottom_bound a hh hp))
  unfold score
  dsimp only [H,W] at co rwrd
  linarith only [co,rwrd]

end
end DiamondDimerizationEntropy.Prism
