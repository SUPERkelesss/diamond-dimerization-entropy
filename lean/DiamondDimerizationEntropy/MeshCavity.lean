module

public import DiamondDimerizationEntropy.MeshCompare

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

/-- A comparison uses one large cube, with a fixed strip of height
T * width d at the bottom and a thinner buffer near the other faces. -/
structure Cavity (m n d R T v : ℕ) (ε r : ℝ) : Prop where
  size : width m = R*width d
  pos : 0 < d
  well : GoodSize d ε
  height : 0 < T
  room : T*width d + shell n ≤ R*width d
  buffer : shell n ≤ v
  slope : ∃ η > 0, 2*(T*width d:ℕ)*η ≤ r/8 ∧ ((v:ℝ)-shell n-2)*η ≥ 1
  pin : ∀ e : Wall m, Good e → ∃ Y, Blocks.Prepared m n e Y

namespace Cavity

theorem valid (a : Cavity m n d R T v ε r) : T ≤ R := by
  by_contra! z
  have b := Nat.mul_lt_mul_of_pos_right z (show 0 < width d from Nat.succ_pos _)
  have c := a.room
  omega

theorem high (a : Cavity m n d R T v ε r) (c : Chart x y (R*width d)) (s : Bool)
    (bg : ∀ z, |g z| ≤ M) (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 200*width d*β ≤ r*r) (hL : 0 ≤ L)
    (close : ∀ U, Free x y 1 (axis s) (T*width d) U →
      U.value (axis s) (T*width d) (magnify d g) ≤
        price x y (axis s) (T*width d) (magnify d g) + u) :
    Blocks.value m s (potential x y d g) ≤
      area (R*width d)*(price x y (axis s) (T*width d) (magnify d g) + u + meshLoss T d r M δ L +
        width d*M*r) + bulkLoss (R*width d) d ε +
      sideLoss (R*width d) (T*width d) (v+2*d) (width d*M) := by
  obtain ⟨η,hη,b,z⟩ := a.slope
  obtain ⟨χ,t⟩ := trim_exists (R*width d) (sub_nonneg.mpr rr') (sub_le_self 1 rr.le) hη z
  have hh := Nat.mul_pos a.height (Nat.succ_pos (2*d))
  have hm := (abs_nonneg (g 0)).trans (bg 0)
  obtain ⟨A,B,h,l,w⟩ := Blocks.open_score a.size a.pos a.well s a.valid hh rr rr' t hη.le
    (by linarith only [b,rr]) (by positivity : 0 ≤ (width d:ℝ)*M) (potential_bound x y d bg)
  obtain ⟨U,f,e⟩ := free_score (σ:=axis s) a.height (a.height.trans_le a.valid)
    c bg ker app rr rr' small hL h l
  have k := mul_le_mul_of_nonneg_left (close U f) (area_pos (hh.trans_le
    (Nat.mul_le_mul_right _ a.valid))).le
  change score _ _ _ _ _ ≤ area (R*width d) *
    (U.value (axis s) _ _ + _) at e
  unfold area at e k ⊢
  linarith only [e,k,w]

theorem low (a : Cavity m n d R T v ε r) (c : Chart x y (R*width d)) (s : Bool)
    (bg : ∀ z, |g z| ≤ M) (hg : Grad x y L g)
    (ker : Kernel x y β K) (app : Approx K g δ)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 200*width d*β ≤ r*r)
    (hq : 0 < q) (hq' : q ≤ 1) {e : Wall m} (he : Good e) :
    area (R*width d) * (price x y (axis s) (T*width d) (magnify d g) - meshLoss T d r M δ L)
      ≤ Blocks.fixedLog e (Blocks.offer m s (potential x y d g)) + bulkLoss (R*width d) d ε +
        sideLoss (R*width d) (T*width d) (v+2*d) (width d*M) +
        wallLoss (R*width d) (shell n+2*d) q := by
  obtain ⟨Y,hy⟩ := a.pin e he
  obtain ⟨η,hη,b,z⟩ := a.slope
  obtain ⟨χ,t⟩ := trim_exists (R*width d) zero_le_one le_rfl hη z
  have hh := Nat.mul_pos a.height (Nat.succ_pos (2*d))
  have hm := (abs_nonneg (g 0)).trans (bg 0)
  have hp := area_pos (hh.trans_le (Nat.mul_le_mul_right _ a.valid))
  rw [← le_div_iff₀' hp,sub_le_iff_le_add]
  apply price_le
  intro V f
  obtain ⟨X,j,h,gap,l,w⟩ := sealed_score (σ:=axis s) a.height (a.height.trans_le a.valid)
    c bg hg ker app rr rr' small f
  have k := Blocks.pinned_score (s:=s) a.size a.pos a.well hy h l t a.buffer a.room hh hη.le
    b (by linarith only [rr']) gap hq hq' (by positivity : 0 ≤ (width d:ℝ)*M)
      (potential_bound x y d bg)
  rw [← sub_le_iff_le_add,le_div_iff₀' hp]
  exact w.trans k

end Cavity

end
end DiamondDimerizationEntropy.Mesh
