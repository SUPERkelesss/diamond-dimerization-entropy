module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshMargin.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshPoint

/-! Both ends of every lifted bond stay close to the coarse current
at a common phase, even for a band abutting a sign change. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism OpenRouting Finset
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {σ : ℕ → Bool} {U : Flow G}
  {P R d T t k : ℕ} {η δ : ℝ}

def reference (x y : G) (σ : ℕ → Bool) (d : ℕ) (U : Flow G) (k : ℕ) (p : Raw) :=
  U.row σ (k/width d) (coord x y (stretch d σ) (k+1) p)

namespace Sealed
variable (a : Sealed x y (width d) σ T U) (g : U.Smooth x y T η)
include a g

theorem close_incoming (ht : t < T) (hk : k ∈ strip d t) (p : G) (j : Fin 4) :
    |(U.refineFlow x y d T).receive x y (stretch d σ) k p j - U.row σ t p j| ≤
      20*width d*η := by
  have u := (g.grad ht).1.nonneg
  have e := width_aux d u
  cases j using Fin.lastCases with
  | last =>
    obtain ⟨b1,b2⟩ := a.close_pair g ht hk p 0 (by decide)
    simp only [Nat.add_zero,abs_le] at b1 b2
    change |1/4 + pair x ((U.refineFlow x y d T).b k) p - (1/4 + U.b (t+1) p)| ≤ _
    rw [pair,abs_le]
    constructor <;> linarith
  | cast i =>
    let q := p-jump x y (stretch d σ k) i
    rw [Flow.receive_h]
    refine (abs_sub_le _ (U.row σ t q i.castSucc) _).trans
      ((add_le_add (a.close_outgoing g ht hk q i.castSucc)
        ((g.row_grad σ ht i.castSucc).jump_le p (stretch d σ k) i)).trans ?_)
    linarith

theorem close_paint (hk : k < T*width d) (p : Raw) (b j) :
    |paint x y σ d T U k p b j - reference x y σ d U k p j| ≤ 22*width d*η := by
  have ht := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (2*d))).mpr hk
  have u := (g.grad ht).1.nonneg
  have e := width_aux d u
  cases b
  · exact (a.close_outgoing g ht (strip_of k d) _ j).trans (by linarith)
  let z := coord x y (stretch d σ) k p
  let f := fun z => U.row σ (k/width d) z j
  have h : |f z - reference x y σ d U k p j| ≤ 2*η := by
    rw [reference,coord_succ,abs_sub_comm]
    exact (g.row_grad σ ht j).signed z _ (.inr rfl) _
  refine (abs_sub_le _ (f z) _).trans
    ((add_le_add (a.close_incoming g ht (strip_of k d) z j) h).trans ?_)
  linarith

theorem close_tile (i : Index T R) (u v : Tile d) (b j) :
    |paint x y σ d T U (level i u) (pos (stretch d σ) i u) b j -
      reference x y σ d U (level i v) (pos (stretch d σ) i v) j| ≤ 32*width d*η := by
  refine (abs_sub_le _ (reference x y σ d U (level i u) (pos (stretch d σ) i u) j) _).trans
    ((add_le_add (a.close_paint g (level_lt i u) _ b j) ?_).trans
      (show 22*width d*η + 5*width d*(2*η) ≤ 32*width d*η by linarith))
  simp only [reference,strip_iff.mp (strip_level i u),strip_iff.mp (strip_level i v)]
  exact (g.row_grad σ i.1.isLt j).tile (stretch d σ) i u v 1

theorem slack (ht : 0 < T) (gap : U.Margin σ T δ) (small : 22*width d*η ≤ δ/2)
    (k : ℕ) (p : Raw) (b j) : |paint x y σ d T U k p b j-1/2| ≤ 1/2-δ/2 := by
  by_cases hk : k < T*width d
  · have ht := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (2*d))).mpr hk
    refine (abs_sub_le _ (reference x y σ d U k p j) _).trans
      ((add_le_add (a.close_paint g hk p b j) (gap _ ht _ j)).trans ?_)
    linarith
  rw [a.paint_top (le_of_not_gt hk)]
  have bound := (abs_nonneg _).trans (gap 0 ht 0 0)
  rw [abs_le]; constructor <;> linarith

theorem trial (ht : 0 < T) (c : Chart x y P) (gap : U.Margin σ T δ)
    (hδ : 0 < δ) (small : 22*width d*η ≤ δ/2) :
    Trial (stretch d σ) (T*width d) P (paint x y σ d T U) := by
  have slack := a.slack g ht gap small
  refine ⟨?_,Flow.deposit_cycle _ _ c,Flow.deposit_h _ _ _ _,Flow.deposit_v _ _ _ _,
    fun _ hk => a.paint_top hk,δ/2,half_pos hδ,slack⟩
  intro k p b
  by_cases hk : k < T*width d
  · refine ⟨fun j => ?_,a.fine_div.deposit_sum _ hk p b⟩
    have e := abs_le.mp (slack k p b j)
    constructor <;> linarith
  rw [show paint x y σ d T U k p b = fun _ => 1/4 from
    funext (a.paint_top (le_of_not_gt hk) p b)]
  exact center_mem

end Sealed
end
end DiamondDimerizationEntropy.Mesh
