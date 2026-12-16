module

public import DiamondDimerizationEntropy.RawUpper
public import DiamondDimerizationEntropy.WallPin
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow (Foot W)
open Prism
variable {R : ℕ}

def rowAt (m : ℕ) (G : Wire → ℝ) : Rows :=
  fun k p s j => G (socket diamond (cell m k p,s) j)

theorem rowAt_valid {G : Wire → ℝ}
    (f : FeasibleBlock (restrictFlow diamond (cube 0 m) G)) :
    Valid plus (width m) (width m) (rowAt m G) := by
  constructor
  · intro k hk p hp b
    have a := (feasible_rows _).mp f (node m k p) b
    have h : rowAt m G k p b =
        fun i => restrictFlow diamond (cube 0 m) G (Packing.wire (node m k p) b i) := by
      funext i
      cases b <;> simp [rowAt,socket,restrictFlow,Packing.wire,fromCell,toCell,node_ok hk hp]
    rw [h]
    exact a
  · intro k _ p _ j _
    simp [rowAt,socket,← horizontal_cell]
  intro k _ p _
  simp [rowAt,socket,← vertical_cell]

def make (m : ℕ) (A : Rows) (e : Wire) :=
  if e.1 ∈ cube 0 m then A (heightOf m e.1) (raw m e.1) false e.2
  else
    let y := GridIce.dst diamond e.2 e.1
    A (heightOf m y) (raw m y) true e.2

theorem make_at {A : Rows} (a : Valid plus (width m) (width m) A)
    {k p} (hk : k < width m) (hp : p ∈ square (width m)) (b j) :
    rowAt m (make m A) k p b j = A k p b j := by
  have in0 := (cell_iff _ _ _).mpr ⟨hk,hp⟩
  cases b
  · simp [rowAt,make,socket,in0]
  let x := GridIce.src diamond j (cell m k p)
  change make m A (x,j) = _
  have eq : GridIce.dst diamond j x = cell m k p := dst_src _ _ _
  by_cases b : x ∈ cube 0 m
  · have h := xyz_mem b
    have f : GridIce.dst diamond j (cell m (heightOf m x) (raw m x)) = cell m k p := by
      rw [cell_xyz b,eq]
    simp only [make,b,ite_true]
    cases j using Fin.lastCases with
    | last =>
      change GridIce.dst diamond 3 _ = _ at f
      rw [vertical_cell] at f
      have r := congrArg (heightOf m) f
      have s := congrArg (raw m) f
      simp only [height_cell,raw_cell] at r s
      rw [← r,← s]
      exact a.ver _ (r.symm ▸ hk) _ h.2
    | cast j =>
      rw [horizontal_cell] at f
      have r := congrArg (heightOf m) f
      have s := congrArg (raw m) f
      simp only [height_cell,raw_cell] at r s
      rw [← r,← s]
      exact a.hor _ h.1 _ h.2 _ (s.symm ▸ hp)
  simp [make,b,eq]

theorem restrict_eq {A : Rows} {G : Wire → ℝ} (h : width m = R*width d)
    (a : Valid plus (R*width d) (R*width d) A)
    (r : ∀ k < width m, ∀ p ∈ square (width m), ∀ b j, rowAt m G k p b j = A k p b j) :
    (split h).restrict G = fill plus A := by
  funext i e
  obtain ⟨x,b,eq⟩ := endpoint e
  rw [← eq,a.fill_at (regular d)]
  have t := r _ (by rw [h]; exact level_lt i x) _ (by rw [h]; exact pos_mem plus i x) b e.val.2
  rw [rowAt,← exact_cell,← shift_socket] at t
  cases b <;> exact t

theorem lower {G : Wire → ℝ} {e : CubicWindow.Wall m} {ε : ℝ}
    (h : width m = R*width d) (hd : 0 < d) (good : GoodSize d ε)
    (ag : Agrees G e) (g : Raw → ℝ) {A : Rows}
    (a : Valid plus (width m) (width m) A)
    (r : ∀ k < width m, ∀ p ∈ square (width m), ∀ b j, rowAt m G k p b j = A k p b j)
    {f : ℕ → Raw → ℝ} (earn : Earns plus R R d A f) :
    Prism.reward (R*width d) g A - total (R*width d) (R*width d) f -
      volume (R*width d) (R*width d) * (rimFrac d+ε) ≤ fixedLog e (prices m g) := by
  rw [h] at a
  have hr := earn.rate a (regular d)
  rw [← restrict_eq h a r] at hr
  have b := (split h).pinned hd good (prices m g) ag hr
  have t : onBase G (prices m g) = Prism.reward (R*width d) g A := by
    rw [Prism.reward,← h,square_sum]
    refine sum_congr rfl fun v _ => congrArg (prices m g v * ·) ?_
    exact congrArg (· - 1/4) (r 0 (Nat.succ_pos _) _ (coord_mem v) true 3)
  rw [t,volume_eq] at b
  rw [total_tiles plus]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,vol,nsmul_eq_mul,
    sub_sub_cancel] at b
  exact b

end
end DiamondDimerizationEntropy.Blocks
