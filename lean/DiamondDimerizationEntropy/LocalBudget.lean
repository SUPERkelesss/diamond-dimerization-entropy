module

/- Adapted from ice-residual-entropy/lean/IceEntropy/LocalBudget.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.LocalPenalty

/-! The linearization of the combined slow and fast penalties has a variation budget independent of the mesh and of the area. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Localize
open Finset Mesh Filter Topology Slow Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N L : ℕ} [NeZero N] [NeZero L] {w : ZMod (L*N) → ℝ}
  {B D α δ : ℝ} {b : Space L N → ℝ} {q : Penalty (ZMod N)}

def Tiled (N : ℕ) [NeZero N] {L : ℕ} [NeZero L] (w : ZMod (L*N) → ℝ) :=
  ByCell (part N) (vertical N w)

theorem tiled_budget {f : Space L N → ℝ} (a : ByCell (part N) f) (e : ∀ p, |f p| ≤ 4) :
    Budget N (X L N) (Y L N) 8 f := by
  let v := fun p => f p/4
  have v' : ByCell (part N) v := fun p z h => by simp only [v,a p z h]
  have h : ∀ p, |v p| ≤ 1 := by
    intro p
    rw [show v p = f p / 4 from rfl,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [e p]
  have t := ((blocks L N) v h).scale 4
  rw [v'.project,show (fun p => 4*v p) = f by funext p; unfold v; ring] at t
  norm_num at t
  exact t

theorem across_budget (a : Region w) (z : Tiled N w) {f : ZMod N → ℝ}
    (h : Budget N 1 0 D f) :
    Budget N (X L N) (Y L N) (8*D) (fun p => w p.2 * f p.1) := by
  have d := le_trans (abs_nonneg _) (h.size 0)
  have w' := tiled_budget z (fun p => (a.bit.abs p.2).trans (by norm_num))
  refine ⟨fun p => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a.bit.abs _)).trans
      ((h.size _).trans (by linarith only [d]))
  intro v hv
  rcases hv with rfl|rfl
  · have s := h.var _ (.inl rfl)
    rw [gap,avg_rect]
    simp only [X,east,slide,Prod.mk_add_mk,add_zero,← mul_sub,abs_mul,← mul_expect,← expect_mul]
    change N * ((𝔼 i, |w i|) * gap (slide 1 f) f) ≤ _
    rw [mul_left_comm]
    exact (mul_le_of_le_one_left (mul_nonneg (res_pos N).le (gap_nonneg _ _))
      (expect_le univ_nonempty fun i _ => a.bit.abs i)).trans (s.trans (by linarith only [d]))
  have s := mul_le_mul_of_nonneg_right (w'.var _ (.inr rfl)) d
  rw [mul_assoc] at s
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (res_pos N).le) s
  rw [gap,gap,expect_mul]
  refine expect_le_expect fun p _ => ?_
  simp only [slide,Y,north,Prod.fst_add,Prod.snd_add,vertical,add_zero,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.size _) (abs_nonneg _)

def pin (a : Region w) (z : Tiled N w) (B : ℝ) : Penalty (Space L N) :=
  fit (part N) (fun _ => B) (vertical N w) z (fun p => a.bit.pos p.2)

def both (a : Region w) (z : Tiled N w) (B : ℝ) (h : 0 ≤ α) (q : Penalty (ZMod N)) :=
  ((pin a z B).times h).plus (lift a q)

theorem pin_budget (a : Region w) (z : Tiled N w) (hb : |B| ≤ 1/4) (h : half b) :
    Budget N (X L N) (Y L N) 8 ((pin a z B).grad b) := by
  have e : project (part (L := L) N) (fun _ => B) = fun _ => B :=
    ByCell.project fun _ _ _ => rfl
  simp only [pin,fit,e]
  apply tiled_budget
  · intro p r eq
    simp only [show vertical N w p = vertical N w r from z _ _ eq,byCell _ b _ _ eq]
  intro p
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have t : |project (part N) b p - B| ≤ 2 := (abs_sub _ _).trans
    ((add_le_add (project_bound (part N) h p) hb).trans (by norm_num))
  exact (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (a.bit.abs _)) t
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem both_budget (a : Region w) (z : Tiled N w) (hb : |B| ≤ 1/4) (ha : 0 ≤ α)
    (e : Tame q D) (h : half b) :
    Budget N (X L N) (Y L N) (α*8+8*D) ((both a z B ha q).grad b) := by
  have t := (pin_budget a z hb h).scale α
  rw [abs_of_nonneg ha] at t
  exact t.add (across_budget a z (e.grad _ (a.bound h)))

end
end DiamondDimerizationEntropy.Localize
