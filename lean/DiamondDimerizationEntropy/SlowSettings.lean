module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowSettings.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowRegion
public import DiamondDimerizationEntropy.FastWitness
public import DiamondDimerizationEntropy.SlowLoad

/-! Choose fast scales, window fraction and regularization before fixing the slow length or the microscopic mesh. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology
open Prism (width)
open scoped BigOperators
open Localize ThermodynamicLimit
noncomputable section

variable {L H h d p A N n : ℕ} [NeZero L] [NeZero A] [NeZero N]
  {c g δ κ ι r K γ ζ η α C : ℝ}

structure Settings (n : ℕ) (δ : ℝ) where
  pos : 0 < δ
  small : δ ≤ 1/32
  g : ℝ
  force : 0 < g
  le : g ≤ δ
  rho : ∀ B : ℝ, |B| ≤ 1/4 → ∀ s, |DiamondBackground.rho B (orient s g)| < 1/20
  H : ℕ
  tall : n ≤ H
  high : 0 < H
  cap : ∀ᶠ N in atTop, ∀ [NeZero N], Fast.CanSeal N H g n (g^2)
  r : ℝ
  K : ℝ
  γ : ℝ
  α : ℝ
  ι : ℝ
  plan : Plan H g n (g^2) r K γ α ι
  slack : r ≤ δ
  tight : n*(2*(r/δ)) ≤ g^2
  p : ℕ
  κ : ℝ
  radius : Radius p ι δ κ
  ζ : ℝ
  η : ℝ
  z : 0 < ζ
  bound : ζ ≤ δ
  y : 0 < η
  tiny : η ≤ ζ*κ^2
  payment : ζ+2*η ≤ 1/(p:ℝ)*(g^2/4)

theorem control (u : Radius p ι δ κ) (d : δ ≤ 1) (hg : 0 < g) :
    ∃ ζ η, 0 < ζ ∧ ζ ≤ δ ∧ 0 < η ∧ η ≤ ζ*κ^2 ∧ ζ+2*η ≤ 1/(p:ℝ)*(g^2/4) := by
  have hd := u.strict.trans_le u.le
  have hp := u.pos
  let ζ := min δ (1/(p:ℝ)*(g^2/12))
  have z : 0 < ζ := by unfold ζ; positivity
  refine ⟨ζ,ζ*κ^2,z,min_le_left _ _,mul_pos z (sq_pos_of_pos u.strict),le_rfl,?_⟩
  have e : ζ*κ^2 ≤ ζ*1 := mul_le_mul_of_nonneg_left ((u.square d).trans d) z.le
  have a : ζ ≤ 1/(p:ℝ)*(g^2/12) := min_le_right _ _
  linarith only [e,a]

theorem settings (n : ℕ) (hd : 0 < δ) (d : δ ≤ 1/32) : Nonempty (Settings n δ) := by
  obtain ⟨v,hv,e⟩ := DiamondBackground.rho_small (by norm_num : (0:ℝ) < 1/20)
  have s : ∀ᶠ g in 𝓝[>] (0:ℝ), Fast.Stable g ∧ g < min δ v :=
    (Fast.stable_near.and (eventually_lt_nhds (by positivity : 0 < min δ v))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨g,⟨b,k⟩,hg⟩ := (s.and self_mem_nhdsWithin).exists
  have gp : 0 < g := hg
  obtain ⟨l,t⟩ := lt_min_iff.mp k
  have y (B : ℝ) (hb : |B| ≤ 1/4) (s : Bool) :
      |DiamondBackground.rho B (orient s g)| < 1/20 := by
    apply e _ (in_J hb)
    cases s <;> simpa [orient,abs_of_pos gp] using t
  have x := sq_pos_of_pos gp
  obtain ⟨H,⟨hn,h⟩,cap⟩ := (((eventually_ge_atTop n).and (eventually_gt_atTop 0)).and
    (Fast.sealing b n x)).exists
  obtain ⟨r,⟨l',m⟩,K,γ,α,ι,pl⟩ := ((Fast.margin_room n hd x).and
    (plans H g x (Nat.cast_nonneg n))).exists
  obtain ⟨p,κ,rad⟩ := radius pl.second (pl.finer.trans pl.tiny) hd
  obtain ⟨ζ,η,z,o,f,a,q⟩ := control rad (d.trans (by norm_num)) gp
  exact ⟨⟨hd,d,g,gp,l.le,y,H,hn,h,cap,r,K,γ,α,ι,pl,l',m,p,κ,rad,ζ,η,z,o,f,a,q⟩⟩

end
end DiamondDimerizationEntropy.Slow
