module

public import DiamondDimerizationEntropy.RawLower
public import DiamondDimerizationEntropy.BlockSplice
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

/-- The extension continues below the test plane. Only the upper and
four lateral walls are pinned. The lower face stays free. -/
def thickness (n : ℕ) := 6*(n+2)+2
def low (m n : ℕ) : Cell :=
  (-(m:ℤ)+thickness n,-(m:ℤ)+thickness n,-(m:ℤ)-1)
def high (m n : ℕ) : Cell :=
  ((m:ℤ)-thickness n,(m:ℤ)-thickness n,(m:ℤ)-thickness n)
def core (m n : ℕ) := Grid3.box (low m n) (high m n)
def surrounding (m n : ℕ) := pad (low m n) (high m n) (6*(n+2))

theorem surround (h : thickness n ≤ m) :
    surrounding m n ⊆ cube 0 (large m) := by
  intro x hx
  simp [surrounding,pad,Grid3.box,low,high,up,down,thickness] at hx
  simp [large,W,mem_cube,abs_le]
  unfold thickness at h
  omega

theorem wide (h : thickness n ≤ m) :
    Width (low m n) (high m n) (6*(n+2)) (width (large m)) := by
  simp [Width,low,high,thickness,width,large,W]
  unfold thickness at h
  omega

theorem clear (v : Shell m) :
    (bond (outerPort v)).1 ∉ surrounding m n := by
  rcases v with ⟨i,x,y⟩
  fin_cases i <;>
    simp [outerPort,bond,socket,port,GridIce.src,diamond,off,e1,e2,Honey.atCell,
      surrounding,pad,Grid3.box,low,high,up,down,thickness] <;> omega

theorem sub_edges (m : ℕ) :
    edges diamond (cube 0 m) ⊆ edges diamond (cube 0 (large m)) := by
  intro e he
  rw [mem_edges] at he ⊢
  exact he.imp (fun h => cube_mono 0 (Nat.le_add_right m (W m)) h)
    (fun h => cube_mono 0 (Nat.le_add_right m (W m)) h)

theorem conditional {e : Wall m} (w : ↥(compatible e) → ℝ) (one : ∑ x, w x = 1) :
    Agrees (expectation Subtype.val w) e := by
  intro v
  have a (x : ↥(compatible e)) :
      flow x.val.val (bond (outerPort v)) = ((e v).toNat:ℝ) := by
    rw [flow,← CubicWindow.trim_bit x.val _ (bond_mem _),outer_bond,
      (mem_filter.mp x.property).2]
  rw [expectation]
  simp only [a,← sum_mul,one,one_mul]

structure Prepared (m n : ℕ) (e : Wall m) (G : Wire → ℝ) : Prop where
  fe : FeasibleBlock (restrictFlow diamond (cube 0 m) G)
  ag : Agrees G e
  flat : ∀ y : Wire, y.1 ∈ core m n → G y = 1/4

def tolerance (k : ℕ) := GridIce.rate k (1/4) / (k:ℝ)^3

theorem tol_pos (hk : 1944 ≤ k) : 0 < tolerance k :=
  div_pos (rate_pos _ (by norm_num)) (pow_pos (Nat.cast_pos.mpr (by omega)) _)

theorem prepare (p : width m = R * width d) (hn : thickness n ≤ m)
    (hk : 1944 ≤ k) (size : width (large m) ≤ k*n)
    (cut : lossArea k k (Blocks.span d) 1 ≤ GridIce.rate k (1/4) * n)
    {η : ℝ} (test : control d (tolerance k) η)
    (small : log (loss m) ≤ vol (large m) * η) (e : Wall m) (he : Good e) :
    ∃ G, Prepared m n e G := by
  let V := ↥(compatible e)
  have z : 0 < (Fintype.card (Block (large m)):ℝ) := by positivity
  have cz := z.trans_le he
  have lp : 0 < loss m := mul_pos (by positivity) (Nat.cast_pos.mpr (CayleyCut.cost_pos _))
  have vp : 0 < ((compatible e).card:ℝ) := pos_of_mul_pos_right cz lp.le
  let : Nonempty V := Fintype.card_pos_iff.mp (by
    change 0 < Fintype.card ↥(compatible e)
    rw [Fintype.card_coe]; exact_mod_cast vp)
  have lo : vol (large m)*(bulkP 0 - η) ≤ log (Fintype.card V) := by
    have h := (count_lower _).trans (log_le_log z he)
    rw [log_mul lp.ne' vp.ne'] at h
    unfold V; rw [Fintype.card_coe]
    linarith only [h,small]
  have a : width (large m) = (3*R)*width d :=
    (CubicWindow.wide m).trans (by change 3*width m = _; rw [p,mul_assoc])
  let B := Blocks.split a
  obtain ⟨w,nn,one,quiet⟩ := test B (fun x : V => x.val) Subtype.val_injective lo
  let Y := expectation (fun x : V => x.val) w
  have f := mean_flow (fun x : V => x.val) w nn one
  have q : B.Quiet (GridIce.rate k (1/4) * (n:ℝ)^3) Y := by
    intro j
    refine (quiet j).trans ?_
    have t : ((width (large m)):ℝ) ≤ k*(n:ℝ) := by exact_mod_cast size
    have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 3) (tol_pos hk).le
    have nz : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [show vol (large m) = (width (large m):ℝ)^3 by simp [vol,card_cube,width]]
    refine g.trans_eq ?_
    rw [mul_pow,tolerance,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nz)]
  have order : (low m n).1 ≤ (high m n).1 ∧ (low m n).2.1 ≤ (high m n).2.1 ∧
      (low m n).2.2 ≤ (high m n).2.2 := by simp [low,high]; omega
  obtain ⟨Z,l,b,flat,g⟩ := B.patch order (surround hn) hk (wide hn) size f cut q
  refine ⟨Z,feasible_iff.mpr ⟨fun y hy => b y (sub_edges m hy),fun x hx =>
      l x ((cube_mono _ (Nat.le_add_right _ _)) hx)⟩,?_,flat⟩
  intro v
  rw [g _ (clear v)]
  exact conditional w one v

end
end DiamondDimerizationEntropy.Blocks
