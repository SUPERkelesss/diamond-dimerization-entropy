module

public import DiamondDimerizationEntropy.MeshCavity

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset Filter Topology OpenRouting SurfaceBlocks
open PairGraph (domain bulkP)
open Blocks (axis shell sideLoss wallLoss bulkLoss)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {σ : ℕ → Bool}
  {T R d m n v : ℕ} {g K : G → ℝ} {ε M L δ β r η q u : ℝ} {s : Bool}

open CubicWindow (Good Wall)

open ThermodynamicLimit

/-- Two finite inequalities with a common additive error before dividing
by the area. The second holds for every admissible fixed wall. -/
structure Bracket (m : ℕ) (s : Bool) (g : Raw → ℝ) (p E : ℝ) : Prop where
  high : Blocks.value m s g ≤ p + E
  low : ∀ e : Wall m, Good e → p ≤ Blocks.fixedLog e (Blocks.offer m s g) + E

theorem Bracket.mono {g : Raw → ℝ} {p E D : ℝ} (a : Bracket m s g p E)
    (h : E ≤ D) : Bracket m s g p D :=
  ⟨a.high.trans (add_le_add_right h _),fun e he => (a.low e he).trans (add_le_add_right h _)⟩

theorem fixed_le {e : Wall m} (h : Good e) (u : Blocks.Prices m) :
    Blocks.fixedLog e u ≤ Blocks.freeLog u := by
  refine sub_le_sub ?_ le_rfl
  exact Real.log_le_log (Blocks.fixed_pos h u)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (Blocks.field_pos _ _).le)

theorem Bracket.two {g : Raw → ℝ} {p E : ℝ} (a : Bracket m s g p E) (he : sIh ≤ sIc) :
    2*p ≤ Blocks.value m s g + Blocks.value m (!s) g + Real.log (CubicWindow.expense m) + 2*E := by
  obtain ⟨e,h,l⟩ := Blocks.finite_logs he (Blocks.offer m s g)
  rw [Blocks.inv_offer] at l
  unfold Blocks.value
  linarith only [l,a.low e h]

theorem Bracket.close {g : Raw → ℝ} {p E : ℝ} (a : Bracket m s g p E) (he : sIh ≤ sIc) :
    |Blocks.value m s g - p| ≤ E := by
  obtain ⟨e,h,_⟩ := Blocks.finite_logs he (Blocks.offer m s g)
  have q : p ≤ Blocks.value m s g + E :=
    (a.low e h).trans (add_le_add_left (fixed_le h _) _)
  exact abs_le.mpr ⟨by linarith only [q],by linarith only [a.high]⟩

theorem Bracket.tie {g : Raw → ℝ} {p q E : ℝ} (a : Bracket m s g p E)
    (b : Bracket m (!s) g q E) (he : sIh ≤ sIc)
    (loss : Real.log (CubicWindow.expense m) ≤ E) : |p-q| ≤ 5*E := by
  have h := b.two he
  rw [Bool.not_not] at h
  rw [abs_le]
  constructor <;> linarith only [h,a.two he,a.high,b.high,loss]

def totalLoss (W t d v z : ℕ) (ε M r e : ℝ) :=
  area W * (e + M*r) + bulkLoss W d ε + sideLoss W t (v+2*d) M +
    wallLoss W (z+2*d) ε

theorem Cavity.bracket (a : Cavity m n d R T v ε r) (c : Chart x y (R*width d)) (s : Bool)
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 200*width d*β ≤ r*r)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hu : 0 ≤ u)
    (close : ∀ U, Free x y 1 (axis s) (T*width d) U →
      U.value (axis s) (T*width d) (magnify d g) ≤
        price x y (axis s) (T*width d) (magnify d g) + u) :
    Bracket m s (potential x y d g)
      (area (R*width d)*price x y (axis s) (T*width d) (magnify d g))
      (totalLoss (R*width d) (T*width d) d v (shell n) ε (width d*M) r
        (u + meshLoss T d r M δ L)) := by
  have hm := (abs_nonneg (g 0)).trans (bg 0)
  have hb := bulk_nonneg
  have hp := area_pos (Nat.mul_pos (a.height.trans_le a.valid) (Nat.succ_pos (2*d)))
  have z : 0 ≤ wallLoss (R*width d) (shell n+2*d) ε := by unfold wallLoss; positivity
  unfold totalLoss
  constructor
  · have k := a.high c s bg ker app rr rr' small hg.nonneg close
    linarith only [k,z]
  intro e he
  have k := a.low c s bg hg ker app rr rr' small hε hε' he
  linarith only [k,mul_nonneg hp.le hu,
    mul_nonneg hp.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg (width d)) hm) rr.le)]

end
end DiamondDimerizationEntropy.Mesh
