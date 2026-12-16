module

public import DiamondDimerizationEntropy.FastRecovery
public import DiamondDimerizationEntropy.SlowStage

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

open ThermodynamicLimit
variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G D : ℕ → ℝ}
  {V : ℕ → P → ℝ} {Z : ∀ n, Flow (ZMod (N n))}
  {U W : P → ℝ} {i : ℕ} {C ε : ℝ} {f : ℝ → ℝ}

def tolerance (n : ℕ) : ℝ := 1 / ((n:ℝ)+32)

theorem tol_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tol_bound (n : ℕ) : tolerance n ≤ 1/32 :=
  one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))

theorem tol_limit : Tendsto tolerance atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+32) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop t

def Tests (N H : ℕ → ℕ) [∀ n, NeZero (N n)] (β G : ℕ → ℝ) :=
  ∀ i : ℕ, Odd i → ∀ D : ℝ, ∀ᶠ n in atTop, ∀ q : Penalty (ZMod (N n)), Tame q D →
    ∃ Z, Witness q (H n) (N n/i) (β n) (G n) Z

theorem supply (he : sIh ≤ sIc) :
    ∃ N H : ℕ → ℕ, ∃ _ : ∀ n, NeZero (N n), ∃ β G,
      Family N H β G ∧ Tests N H β G := by
  choose H N nz G β a using fun n => Slow.stage he n (tol_pos n) (tol_bound n)
  let : ∀ n, NeZero (N n) := nz
  refine ⟨N,H,nz,β,G,⟨tendsto_atTop_mono (fun n => (a n).fine) tendsto_id,
    tendsto_atTop_mono (fun n => (a n).tall) tendsto_id,?_,?_,?_,fun n => (a n).room⟩,?_⟩
  · intro i hi
    filter_upwards [eventually_ge_atTop i] with n hn
    exact (a n).odd i hi hn
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => (a n).bound) tol_limit
  · exact squeeze_zero (fun n => (a n).force.le) (fun n => (a n).small) tol_limit
  intro i hi D
  filter_upwards [eventually_ge_atTop i,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop D)] with n hn dn q t
  refine (a n).test i hi hn q ⟨Nat.cast_nonneg _,?_,?_⟩
  · exact fun v h => ⟨(t.cost v h).1,(t.cost v h).2.trans dn⟩
  exact fun v h => (t.grad v h).mono dn

end
end DiamondDimerizationEntropy.Fast
