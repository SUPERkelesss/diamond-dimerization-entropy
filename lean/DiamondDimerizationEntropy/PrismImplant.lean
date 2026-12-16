module

public import DiamondDimerizationEntropy.SignedRaw
public import DiamondDimerizationEntropy.PrismCredit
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

def shell (n : ℕ) := thickness n + 1

theorem implant (b : Prepared m n e G) (a : Trial (axis s) H S A)
    (t : Trim (width m) (shell n) v 1 η χ) (hv : shell n ≤ v)
    (ht : H + shell n ≤ width m) (hη : 0 ≤ η) (hδ : 2*H*η ≤ δ)
    (sm : δ ≤ 1/4) (gap : ∀ k p b j, |A k p b j-1/2| ≤ 1/2-δ) :
    ∃ U Y, Valid (axis s) (width m) (width m) U ∧
      Agrees Y e ∧ rowAt m Y = orient (width m) s U ∧
      (∀ k < H, ∀ p ∈ square (width m), Deep (width m) v p → U k p = A k p) ∧
      (∀ k ≥ H, k+shell n < width m →
        ∀ p ∈ square (width m), Deep (width m) (shell n) p → ∀ b j, U k p b j = 1/4) := by
  let X := cut (axis s) H A χ
  have x : Valid (axis s) (width m) (width m) X := a.cut_valid_large t hη hδ sm gap
  have c : Confined m n X := by
    intro k hk p hp no
    by_cases r : H ≤ k
    · exact a.cut_top r p
    apply cut_off t
    intro dep
    exact no ⟨by unfold shell at ht; omega,dep⟩
  let Y := graft m G (orient (width m) s X)
  let U := orient (width m) s (rowAt m Y)
  have y := graft_valid b (straight x) (confined_orient s c)
  have inU (k) (h : k + thickness n < width m) (p) (hp : p ∈ square (width m))
      (dep : Deep (width m) (shell n) p) : U k p = X k p := by
    have i : Inner m n k (reflect (width m) s p) :=
      ⟨h,(reflect_deep _ _ _ _).mpr dep⟩
    unfold U Y
    rw [orient,graft_in b (straight x) (by omega) ((reflect_square _ _ _).mpr hp) i]
    simp only [orient,reflect_twice]
  refine ⟨U,Y,oriented s y,graft_wall b (straight x) (confined_orient s c),
    (orient_twice _ _ _).symm,?_,?_⟩
  · intro k hk p hp dep
    rw [inU k (by unfold shell at ht; omega) p hp (deep_weaken hv dep)]
    funext l j
    unfold X
    rw [cut_on t dep,shrink]
    ring
  intro k hk hh p hp dep
  rw [inU k (by unfold shell at hh; omega) p hp dep]
  exact a.cut_top hk p

theorem signed_lower {U : Rows} {Y : Wire → ℝ}
    (h : width m = R*width d) (hd : 0 < d) (good : GoodSize d ε)
    (a : Valid (axis s) (width m) (width m) U) (ag : Agrees Y e)
    (id : rowAt m Y = orient (width m) s U) (earn : Earns (axis s) R R d U f)
    (g : Raw → ℝ) :
    score (R*width d) (R*width d) g U f -
      volume (R*width d) (R*width d) * (rimFrac d+ε) ≤ fixedLog e (offer m s g) := by
  have y := straight a
  rw [h] at id
  have w := lower h hd good ag (g ∘ reflect (width m) s)
    (A:=orient (R*width d) s U) (by rwa [← h]) (by rw [id]; intros; rfl) (straight_credit earn)
  rw [total_orient,← h,← reward_orient,orient_twice] at w
  rw [score,← h]
  exact w

end
end DiamondDimerizationEntropy.Blocks
