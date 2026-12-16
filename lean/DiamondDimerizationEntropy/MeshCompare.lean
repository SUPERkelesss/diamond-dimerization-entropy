module

public import DiamondDimerizationEntropy.MeshPrice
public import DiamondDimerizationEntropy.PrismClipLower

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset Filter Topology OpenRouting SurfaceBlocks
open PairGraph (domain bulkP)
open Blocks (axis shell sideLoss wallLoss bulkLoss)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {σ : ℕ → Bool}
  {T R d m n v : ℕ} {g K : G → ℝ} {ε M L δ β r η q u : ℝ} {s : Bool}

def area (W : ℕ) := (W:ℝ)*W
theorem area_pos {W : ℕ} (h : 0 < W) : 0 < area W := by unfold area; positivity

def meshLoss (T d : ℕ) (r M δ L : ℝ) :=
  (width d:ℝ)*(2*r*(M+T*bulkP 0) + δ + L)

omit [Fintype G] in
theorem score_area (x y : G) (d T P : ℕ) (g : G → ℝ) (A : Rows) (f : ℕ → Raw → ℝ) :
    score (T*width d) P (potential x y d g) A f =
      area P*(width d*(pairing x y P g A - amount d T P f)) := by
  rw [score_eq,area,unit]; ring

theorem free_score (ht : 0 < T) (hr : 0 < R) (c : Chart x y (R*width d))
    (bg : ∀ z, |g z| ≤ M) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 200*width d*β ≤ r*r) (hL : 0 ≤ L)
    {A : Rows} {B : ℕ → Raw → PairGraph.Tilt}
    (a : Torus (stretch d σ) (T*width d) (R*width d) A)
    (b : Averaged (stretch d σ) T R d A B) :
    ∃ U, Free x y 1 (stretch d σ) (T*width d) U ∧
      score (T*width d) (R*width d) (potential x y d g) A (penalty B) ≤
        area (R*width d)*(U.value (stretch d σ) (T*width d) (magnify d g) +
          meshLoss T d r M δ L) := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have k := mul_le_of_le_one_right rr.le rr'
  obtain ⟨U,u,sm,e⟩ := upper a b (stretch_reg d σ) c hr ht ker app bg rr rr'
    (by linarith only [k,small,rr])
  rw [bands_stretch] at u e
  obtain ⟨V,v,l⟩ := u.expand sm bg rr rr' (by linarith only [k,small,rr])
  refine ⟨V,v,?_⟩
  rw [score_area,meshLoss]
  apply mul_le_mul_of_nonneg_left _ (area_pos (Nat.mul_pos hr (Nat.succ_pos _))).le
  linarith only [l,mul_le_mul_of_nonneg_left e w.le,mul_nonneg w.le hL]

theorem sealed_score (ht : 0 < T) (hr : 0 < R) (c : Chart x y (R*width d))
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g)
    (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 200*width d*β ≤ r*r)
    {V : Flow G} (v : Sealed x y 1 (stretch d σ) (T*width d) V) :
    ∃ X f, Trial (stretch d σ) (T*width d) (R*width d) X ∧
      (∀ k p b j, |X k p b j-1/2| ≤ 1/2-r/8) ∧ Earns (stretch d σ) T R d X f ∧
      area (R*width d) * (V.value (stretch d σ) (T*width d) (magnify d g) -
        meshLoss T d r M δ L) ≤ score (T*width d) (R*width d) (potential x y d g) X f := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have k := mul_le_of_le_one_right rr.le rr'
  obtain ⟨U,u,sm,t,l⟩ := compress_lower v ker app bg rr rr' (by linarith only [k,small,rr])
  obtain ⟨X,f,a,slack,e,_,z⟩ := lower c hr ht u sm t (by positivity) rr rr'
    (by linarith only [small,mul_pos rr rr]) (by linarith only [k,small,rr]) hg
  refine ⟨X,f,a,by rw [show r/8 = r/4/2 by ring]; exact slack,e,?_⟩
  rw [score_area,meshLoss]
  apply mul_le_mul_of_nonneg_left _ (area_pos (Nat.mul_pos hr (Nat.succ_pos _))).le
  linarith only [l,mul_le_mul_of_nonneg_left z w.le]

omit [Fintype G] in
theorem potential_bound {g : G → ℝ} (x y : G) (d : ℕ) (bg : ∀ z, |g z| ≤ M)
    (p : Raw) : |potential x y d g p| ≤ width d*M := by
  rw [potential,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (bg _) (by positivity)

omit [Fintype G] in
theorem Chart.multiple {P W : ℕ} (c : Chart x y P) (h : P ∣ W) : Chart x y W := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨fun v p => ?_,c.onto⟩
  rw [show move (P*k) v p = move P (v.1*k,v.2*k) p by ext <;> simp [move] <;> ring]
  exact c.period _ _

end
end DiamondDimerizationEntropy.Mesh
