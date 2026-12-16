module

public import DiamondDimerizationEntropy.MeshAvailable
public import DiamondDimerizationEntropy.MeshPolish

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset Filter Topology OpenRouting SurfaceBlocks
open PairGraph (domain bulkP)
open Blocks (axis shell sideLoss wallLoss bulkLoss)
open scoped BigOperators
noncomputable section

variable {L H N n d l m R T v D K A W : ℕ} {ε C r η : ℝ}
open ThermodynamicLimit

variable [NeZero L]

/-- The same size, area and expense estimate work for the whole test class. -/
structure Observations (L H N m : ℕ) [NeZero L] [NeZero N] (a C η : ℝ) : Prop where
  pos : 0 < a
  loss : Real.log (CubicWindow.expense m) ≤ a*(N*η)
  read : ∀ s : Bool, ∀ {g : Space L N → ℝ}, Test L N C g →
    Bracket m s (g ∘ proj (X L N) (Y L N))
      (a * price (X L N) (Y L N) (axis s) (H*N) g) (a*(N*η))

def Tracks (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N → ∃ m a, Observations L H N m a C η

theorem moment (o : Odd L) (hc : 0 ≤ C) (he : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ d in atTop, ∀ᶠ N in atTop, Tracks L H d N C η := by
  have q : 0 < η/6 := by positivity
  filter_upwards [eventually_gt_atTop 0,free_to_sealed L hc q] with H hh b
  obtain ⟨r,hr,hr',er⟩ := small_factor (3*C+2*H*bulkP 0) q
  obtain ⟨k,hk,radius_err⟩ := choose_radius hc q
  obtain ⟨ε,hε,hε',u⟩ := available o hc hh hr q
  filter_upwards [u] with d hd
  have w : 0 < (200:ℝ)*width d := by unfold width; positivity
  filter_upwards [hd,eventually_ge_atTop k,kernel_small L hk w (mul_pos hr hr),b] with N h hn hs bt
  intro inst odd dvd
  obtain ⟨m,n,R,T,v,a⟩ := h odd dvd
  obtain ⟨pos,le,_,_⟩ := radius hk hn
  have p := area_pos (Nat.mul_pos (a.height.trans_le a.valid) (Nat.succ_pos (2*d)))
  refine ⟨m,_,p,a.loss.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by linarith only [he]) (Nat.cast_nonneg N)) p.le),?_⟩
  intro s g hg
  have z := a.compare s odd hε hε' hc q bt pos le hr hr' hs (radius_err N hn) er hg
  rwa [show 6*(η/6) = η by ring] at z

namespace Observations
variable [NeZero N] {a : ℝ} {f g : Space L N → ℝ}
  (b : Observations L H N m a C η) (he : sIh ≤ sIc)
include b he

theorem tie (s : Bool) (h : Test L N C f) :
    |price (X L N) (Y L N) (axis s) (H*N) f -
      price (X L N) (Y L N) (axis (!s)) (H*N) f| ≤ N*(5*η) := by
  have y := (b.read s h).tie (b.read (!s) h) he b.loss
  rw [← mul_sub,abs_mul,abs_of_pos b.pos] at y
  exact le_of_mul_le_mul_left (y.trans_eq (by ring)) b.pos

theorem submod (s : Bool) (h : Test L N C f) (k : Test L N C g) :
    let P := price (X L N) (Y L N) (axis s) (H*N)
    P (f ⊓ g) + P (f ⊔ g) ≤ P f + P g + N*(4*η) := by
  let P := price (X L N) (Y L N) (axis s) (H*N)
  let V (f : Space L N → ℝ) := Blocks.value m s (f ∘ proj (X L N) (Y L N))
  have e : V (f ⊓ g) + V (f ⊔ g) ≤ V f + V g :=
    Blocks.value_submod m s (f ∘ proj (X L N) (Y L N)) (g ∘ proj (X L N) (Y L N))
  have t (u) (h : Test L N C u) : |V u - a*P u| ≤ a*(N*η) := (b.read s h).close he
  change P _ + P _ ≤ P _ + P _ + _
  apply le_of_mul_le_mul_left _ b.pos
  linarith only [e,(abs_le.mp (t _ (h.inf k))).1,(abs_le.mp (t _ (h.sup k))).1,
    (abs_le.mp (t _ h)).2,(abs_le.mp (t _ k)).2]

end Observations

end
end DiamondDimerizationEntropy.Mesh
