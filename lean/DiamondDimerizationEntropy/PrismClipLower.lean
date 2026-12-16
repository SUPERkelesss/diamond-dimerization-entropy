module

public import DiamondDimerizationEntropy.PrismImplant
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow (Foot W Wall large Good compatible trim wall loss expense P)
open Prism
variable {R : ℕ}

open Filter Topology
variable {n k : ℕ}

open CubicWindow (turn finite_test full_pos)
open ThermodynamicLimit

variable {T S H : ℕ} {s : Bool} {A : Rows} {B : ℕ → Raw → Tilt} {f : ℕ → Raw → ℝ}

variable {η δ ε q C : ℝ} {v : ℕ} {χ g : Raw → ℝ} {e : Wall m} {G : Wire → ℝ}

/-- Separate the shallow layer's broad taper from the narrow strip
along the five pinned faces. Only the narrow error extends to full height. -/
def sideLoss (S H b : ℕ) (C : ℝ) := 4*(b:ℝ)*S*(2*C+H*bulkP 0)
def wallLoss (S z : ℕ) (q : ℝ) :=
  S*(S:ℝ)*S*(q*bulkP 0) + 5*z*S*S*bulkP 0
def bulkLoss (S d : ℕ) (ε : ℝ) := volume S S * (rimFrac d + ε)

theorem pinned_score (h : width m = R*width d) (hd : 0 < d) (good : GoodSize d ε)
    (b : Prepared m n e G) (a : Trial (axis s) (T*width d) (R*width d) A)
    (earn : Earns (axis s) T R d A f)
    (t : Trim (R*width d) (shell n) v 1 η χ) (hv : shell n ≤ v)
    (ht : T*width d + shell n ≤ R*width d) (hh : 0 < T*width d)
    (hη : 0 ≤ η) (hδ : 2*(T*width d:ℕ)*η ≤ δ)
    (sm : δ ≤ 1/4) (gap : ∀ k p b j, |A k p b j-1/2| ≤ 1/2-δ)
    (hq : 0 < q) (hq' : q ≤ 1) (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) :
    score (T*width d) (R*width d) g A f ≤ fixedLog e (offer m s g) +
      bulkLoss (R*width d) d ε + sideLoss (R*width d) (T*width d) (v+2*d) C +
      wallLoss (R*width d) (shell n+2*d) q := by
  obtain ⟨U,Y,u,ag,id,cp,rest⟩ := implant b a (h ▸ t : Trim (width m) (shell n) v 1 η χ)
    hv (by rwa [h]) hη hδ sm gap
  have au := u
  rw [h] at au cp rest
  have l := signed_lower h hd good u ag id (earn.extend hq hq' cp rest) g
  have ts : T*width d ≤ R*width d := by omega
  have c := fee_total ts hq.le hq' (fun k hk p hp => earn.nonneg hk hp)
    (v+2*d) (shell n+2*d)
  have w := reward_compare (b:=v+2*d) (a.valid _) au hh (hh.trans_le ts) le_rfl hC hg
    (by
      intro p hp dep
      rw [bottom,bottom,cp 0 hh p hp (deep_weaken (by omega) dep),sub_self,abs_zero])
  rw [mul_zero,mul_zero,add_zero] at w
  unfold score at l ⊢
  unfold bulkLoss sideLoss wallLoss
  linarith only [l,c,w]

theorem open_score (h : width m = R*width d) (hd : 0 < d) (good : GoodSize d ε)
    (s : Bool) (ht : T ≤ R) (hh : 0 < T*width d)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (t : Trim (R*width d) (shell n) v (1-r) η χ)
    (hη : 0 ≤ η) (bound : 2*(T*width d:ℕ)*η ≤ r/4)
    (hC : 0 ≤ C) (hg : ∀ p, |g p| ≤ C) :
    ∃ U F, Torus (axis s) (T*width d) (R*width d) U ∧ Averaged (axis s) T R d U F ∧
      value m s g ≤ score (T*width d) (R*width d) g U (penalty F) +
        bulkLoss (R*width d) d ε + sideLoss (R*width d) (T*width d) (v+2*d) C +
        (R*width d:ℕ)*(R*width d:ℕ)*(C*r) := by
  obtain ⟨A,B,a,av,l⟩ := signed_upper h hd good s g ht
  obtain ⟨U,F,q,f,c⟩ := clip_score a av (by rw [← h]; exact Nat.succ_pos _)
    hh (Nat.succ_pos _) hr hr' t hη bound hC hg
  refine ⟨U,F,q,f,?_⟩
  unfold bulkLoss sideLoss
  linarith only [c,l]

end
end DiamondDimerizationEntropy.Blocks
