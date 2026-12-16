module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridDiscrepancy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridAnnulus
public import DiamondDimerizationEntropy.TaperDifference
public import DiamondDimerizationEntropy.GridLaw

/-! From discrepancy on grid rectangles to a bound on the cut error.
Each of the eight (layer sign, port) classes changes only one coordinate. -/

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section
variable (σ : Stack) (D : Finset Cell)
variable {l r : Cell} {n : ℕ} {q : Bond σ D → ℝ} {B : ℝ} {S : Finset (Vertex D)}

abbrev Tag := Bool × Fin 4
def tag (e : Bond σ D) : Tag := (σ e.val.1.2.2,e.val.2)

def part (q : Bond σ D → ℝ) (S : Finset (Vertex D)) (i : Tag) (e : Bond σ D) :=
  if tag σ D e = i ∧ head σ D e ∈ S then q e else 0

def Discrepancy (q : Bond σ D → ℝ) (S : Finset (Vertex D)) (B : ℝ) :=
  ∀ i : Tag, ∀ u w : Cell,
    |∑ e, if e.val.1 ∈ box u w then part σ D q S i e else 0| ≤ B

def charge (l r : Cell) (n : ℕ) (q : Bond σ D → ℝ) (S : Finset (Vertex D))
    (i : Tag) :=
  ∑ e : Bond σ D, (n:ℝ) *
    (taper l r n (e.val.1 + off i.1 i.2)-taper l r n e.val.1) * part σ D q S i e

theorem expand_charge (sub : pad l r n ⊆ D) (q : Bond σ D → ℝ) (S : Finset (Vertex D)) :
    (n:ℝ) * err (tail σ D) (head σ D) (lift D (taper l r n)) q S =
      ∑ i, charge σ D l r n q S i := by
  unfold charge err
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (tag σ D e)]
  · simp only [part,true_and,head,tail,lift_site sub,tag,dst]
    split <;> ring
  · intro j _ ne
    simp [part,Ne.symm ne]
  · simp

theorem taper_bound (hl : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (hn : 0 < n) (sub : pad l r n ⊆ D) (hB : 0 ≤ B)
    (flat : Discrepancy σ D q S B) :
    (n:ℝ) * |err (tail σ D) (head σ D) (lift D (taper l r n)) q S| ≤ 16*B := by
  have a (i : Tag) : |charge σ D l r n q S i| ≤ 2*B :=
    taper_difference hl hn i.1 i.2 (fun e : Bond σ D => e.val.1)
      (part σ D q S i) B hB (flat i)
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,expand_charge σ D sub]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => a i).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Tag]
  norm_num
  linarith

theorem inner_bound (hl : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) (hB : 0 ≤ B) (flat : Discrepancy σ D q S B) :
    ((n:ℝ)+2) * |err (tail σ D) (head σ D) (inner D l r n) q S| ≤ 16*B := by
  simpa only [inner,Nat.cast_add,Nat.cast_ofNat] using taper_bound σ D hl
    (show 0 < n+2 by omega) ((pad_mono _ _ (by omega)).trans sub) hB flat

theorem outer_bound (hl : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) (hB : 0 ≤ B) (flat : Discrepancy σ D q S B) :
    ((n:ℝ)+2) * |err (tail σ D) (head σ D) (outer D l r n) q S| ≤ 16*B := by
  let u := down l (5*(n+2))
  let w := up r (5*(n+2))
  have hu : u.1 ≤ w.1 ∧ u.2.1 ≤ w.2.1 ∧ u.2.2 ≤ w.2.2 := by
    simp only [u,w,down,up]
    omega
  have hp : pad u w (n+2) ⊆ D := by
    rw [show pad u w (n+2) = pad l r (5*(n+2)+(n+2)) from pad_add _ _ _ _,
      show 5*(n+2)+(n+2)=6*(n+2) by omega]
    exact sub
  have e : err (tail σ D) (head σ D) (outer D l r n) q S =
      -err (tail σ D) (head σ D) (lift D (taper u w (n+2))) q S := by
    rw [err,err,← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [outer,u,w]
    split <;> ring
  rw [e,abs_neg]
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    taper_bound σ D hu (show 0 < n+2 by omega) hp hB flat

end

end DiamondDimerizationEntropy.GridIce
