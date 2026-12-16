module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowTrace.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowBlocks

/-! The one-dimensional profile is the fast horizontal mean followed
by a block average over one fast period of the slow axis. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open scoped BigOperators
noncomputable section

variable {L N d T : ℕ} [NeZero L] [NeZero N] {σ : ℕ → Bool}
  {r C δ η : ℝ} {U : Flow (Space L N)} {f : Space L N → ℝ}

def profile (b : Space L N → ℝ) (i : ZMod L) := 𝔼 j, 𝔼 x, b (x,pack L N (i,j))

theorem via_profile (g : ZMod L → ℝ) (b : Space L N → ℝ) :
    dot (fun p => g (part N p)) b = dot g (profile b) := by
  rw [dot,avg_blocks]
  simp only [part,band_pack,← mul_expect,dot,profile]

theorem project_profile (b : Space L N → ℝ) (p : Space L N) :
    project (part N) b p = profile b (part N p) := by
  let g (i : ZMod L) := if i = part N p then (1:ℝ) else 0
  have e : ByCell (part N) (fun z : Space L N => g (part N z)) :=
    fun _ _ h => congrArg g h
  have a := e.dot b
  rw [via_profile,via_profile] at a
  have eval (v : ZMod L → ℝ) : dot g v = v (part N p)/L := by
    simp [dot,g,expect_eq_sum_div_card,ZMod.card]
  rw [eval,eval] at a
  have h := (div_left_inj' (res_pos L).ne').mp a
  refine Eq.trans ?_ h
  have d (j x : ZMod N) :
      project (part N) b (x,pack L N (part N p,j)) = project (part N) b p :=
    byCell _ _ _ _ (band_pack (part N p) j)
  simp only [profile,d,Fintype.expect_const]

theorem profile_bound (b : Space L N → ℝ) (h : ∀ p, |b p| ≤ 1) (i : ZMod L) :
    |profile b i| ≤ 1 := by
  have e := project_bound (part N) h (0,pack L N (i,0))
  rwa [project_profile,part,band_pack] at e

theorem profile_gap (b : Space L N → ℝ) (j : ℕ) :
    gap (slide (hopY L N j) (project (part N) b)) (project (part N) b) =
      gap (slide (j:ZMod L) (profile b)) (profile b) := by
  rw [gap,avg_blocks]
  simp only [slide,project_profile,part,hopY,Prod.snd_add,pack_move,band_pack,Fintype.expect_const,gap]

theorem translates {s : Bool} (a : Rules N (X L N) (Y L N) T (2*C+2*r*2) η)
    (hr : 0 < r) (b : Budget N (X L N) (Y L N) C f)
    (u : Wins N (X L N) (Y L N) (DiamondDimerizationEntropy.Blocks.axis s) T f (regularizer (part N) r hr.le).cost U)
    (j : ℕ) {c : ℝ} (e : Budget N (X L N) (Y L N) C (fun p => f (p+hopY L N j)+c))
    (hδ : 0 < δ) :
    r*δ*gap (slide (j:ZMod L) (profile (U.b 0))) (profile (U.b 0)) ≤
      2*(r*δ^2 + η + 8*r*extent f (fun p => f (p+hopY L N j)+c)) := by
  rw [← profile_gap]
  exact a.translation (blocks L N) hr b u (preserves L N j) e hδ

end
end DiamondDimerizationEntropy.Slow
