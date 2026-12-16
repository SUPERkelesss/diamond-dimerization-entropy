module

public import DiamondDimerizationEntropy.QuietWall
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

/-- Points away from the four vertical sides. -/
def Deep (s b : ℕ) (p : Raw) :=
  (b:ℤ) ≤ p.1 ∧ p.1+b < s ∧ (b:ℤ) ≤ p.2 ∧ p.2+b < s

def Inner (m n k : ℕ) (p : Raw) :=
  k+thickness n < width m ∧ Deep (width m) (thickness n+1) p

theorem inner_foot {p : Raw} (a : Inner m n k p) (b j) :
    (socket diamond (cell m k p,b) j).1 ∈ core m n := by
  unfold Inner Deep width at a
  cases b <;> fin_cases j <;>
    simp [socket,cell,GridIce.src,diamond,off,e1,e2,e3,core,Grid3.box,low,high] <;> omega

theorem core_sub : core m n ⊆ surrounding m n := by
  simpa [core,surrounding] using
    pad_mono (low m n) (high m n) (Nat.zero_le (6*(n+2)))

def Confined (m n : ℕ) (A : Rows) :=
  ∀ k < width m, ∀ p ∈ square (width m), ¬Inner m n k p → ∀ b j, A k p b j = 1/4

def graft (m : ℕ) (G : Wire → ℝ) (A : Rows) (y : Wire) :=
  G y + make m A y - 1/4

variable {e : Wall m} {G : Wire → ℝ} {A : Rows}
    (b : Prepared m n e G) (v : Valid plus (width m) (width m) A) (c : Confined m n A)

theorem graft_at {p : Raw} (_hk : k < width m) (_hp : p ∈ square (width m)) (s j) :
    rowAt m (graft m G A) k p s j =
      rowAt m G k p s j + rowAt m (make m A) k p s j - 1/4 := rfl

include b v in
theorem graft_in {p : Raw} (hk : k < width m) (hp : p ∈ square (width m)) (h : Inner m n k p) :
    rowAt m (graft m G A) k p = A k p := by
  funext s j
  rw [graft_at hk hp,make_at v hk hp]
  have f : rowAt m G k p s j = 1/4 := b.flat _ (inner_foot h s j)
  rw [f,add_comm,add_sub_cancel_right]

include v c in
theorem graft_out {p : Raw} (hk : k < width m) (hp : p ∈ square (width m)) (h : ¬Inner m n k p) :
    rowAt m (graft m G A) k p = rowAt m G k p := by
  funext s j
  rw [graft_at hk hp,make_at v hk hp,c _ hk _ hp h,add_sub_cancel_right]

include b v c in
theorem graft_valid : Valid plus (width m) (width m) (rowAt m (graft m G A)) := by
  have a := rowAt_valid b.fe
  constructor
  · intro k hk p hp s
    by_cases d : Inner m n k p
    · rw [graft_in b v hk hp d]; exact v.ok k hk p hp s
    rw [graft_out v c hk hp d]
    exact a.ok k hk p hp s
  · intro k hk p hp j hq
    simp [rowAt,socket,← horizontal_cell]
  intro k _ p _
  simp [rowAt,socket,← vertical_cell]

include b v c in
theorem graft_wall : Agrees (graft m G A) e := by
  intro i
  let a := (outerPort i).1.1
  let k := heightOf m a.val
  let p := raw m a.val
  have u : cell m k p = a.val := cell_xyz a.property
  have eq : socket diamond (cell m k p,(outerPort i).1.2) (outerPort i).2 =
      bond (outerPort i) := by rw [u]; rfl
  have no : ¬Inner m n k p := by
    intro h
    have r := inner_foot h (outerPort i).1.2 (outerPort i).2
    rw [eq] at r
    exact clear i (core_sub r)
  have h := xyz_mem a.property
  have z := congrArg (fun f : Bool → Tilt => f (outerPort i).1.2 (outerPort i).2)
    (graft_out (G:=G) v c h.1 h.2 no)
  change rowAt m (graft m G A) k p _ _ = rowAt m G k p _ _ at z
  rw [rowAt,rowAt,eq] at z
  exact z.trans (b.ag i)

end
end DiamondDimerizationEntropy.Blocks
