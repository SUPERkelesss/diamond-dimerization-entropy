module

public import DiamondDimerizationEntropy.SwitchCost
@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (bulkP)
open DiamondDimerizationEntropy.Blocks (axis)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {U V : Flow G} {T N t : ℕ} {K f b g : G → ℝ} {σ τ : ℕ → Bool}
  {β r ε δ M C h D η : ℝ}

variable {L k H d : ℕ}

open ThermodynamicLimit

/-- The extra comparison required for dimers: reverse only an initial
interval, of any length up to one horizontal period. -/
def Switches (N : ℕ) (x y : G) (T : ℕ) (C η : ℝ) :=
  ∀ t ≤ N, SamePrice N x y (axis true) (reversed t) T C η

def SwitchReady (L H d N : ℕ) [NeZero L] (C η : ℝ) :=
  ∀ [NeZero N], Odd N → width d ∣ N → Switches N (X L N) (Y L N) (H*N) C η

theorem switch_surface [NeZero L] (he : sIh ≤ sIc) (o : Odd L) (hc : 0 ≤ C) (hp : 0 < η) :
    ∀ᶠ H in atTop, ∀ᶠ d in atTop, ∀ᶠ N in atTop, SwitchReady L H d N C η := by
  have q : 0 < η/8 := by positivity
  obtain ⟨D,hD,approx⟩ := approximation L hc q
  obtain ⟨r,rr,rr',rh⟩ := small_factor (2*D+bulkP 0) q
  obtain ⟨k,hk,rad⟩ := choose_radius hD q
  let M := kernelCap L k
  have hm : 0 < M := zero_lt_one.trans_le (cap_one _ _)
  let h := M*(D+η/8)/(r/8)^2
  have high : 0 < h := by unfold h; positivity
  have cost : M*(D+η/8) ≤ h*(r/8)^2 := le_of_eq (div_mul_cancel₀ _ (by positivity)).symm
  let B := max C (M*(4*h))
  have b : 0 ≤ B := hc.trans (le_max_left _ _)
  filter_upwards [rules he o b q,free_to_sealed L hD q,eventually_gt_atTop 0] with H w z hh
  filter_upwards [w] with d a
  filter_upwards [a,z,approx,eventually_ge_atTop k] with N y sealTop polish hn
  intro inst odd dvd t ht f hf
  have u := y odd dvd
  have eq : SamePrice N (X L N) (Y L N) (axis true) (axis false) (H*N) (M*(4*h)) (η/8) :=
    fun e => u.tie true (e.mono (le_max_right _ _))
  obtain ⟨g,hg,p⟩ := polish hf
  let P σ := optimum N (X L N) (Y L N) σ (H*N)
  have a₁ : |P (axis true) f - P (axis false) f| ≤ η/8 :=
    u.tie true (hf.mono (le_max_left _ _))
  have a₂ : |P (axis false) g - P (reversed t) g| ≤ 5*(η/8) :=
    switched_test hg sealTop hh ht hk hn (rad N hn) rr rr' rh q high cost eq
  have lip (σ) : |P σ f - P σ g| ≤ η/8 := (optimum_lip _ _ _ _ _ _ _).trans p
  change |P (axis true) f - P (reversed t) f| ≤ η
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp a₁,abs_le.mp a₂,abs_le.mp (lip (axis false)),
    abs_le.mp (lip (reversed t))]

end
end DiamondDimerizationEntropy.Mesh
