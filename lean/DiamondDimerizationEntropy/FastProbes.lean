module

public import DiamondDimerizationEntropy.FastSupply
public import DiamondDimerizationEntropy.FastInfimum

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

/-- Make the penalty stiff only after taking the fine-grid estimate
for each fixed strength. No uniform recovery rate is needed. -/
structure Probes (i : ℕ) (W : P → ℝ) (C : ℝ) (N H : ℕ → ℕ) [∀ n, NeZero (N n)]
    (β G D : ℕ → ℝ) (Z : ∀ n, Flow (ZMod (N n))) : Prop where
  family : Family N H β G
  odd : Odd i
  pos : ∀ n, 0 ≤ D n
  grows : Tendsto D atTop atTop
  witness : ∀ n, Witness (force (N n) W (pos n)) (H n) (N n/i) (β n) (G n) (Z n)
  bound : Upper (fun n => score (force (N n) W (pos n)) (Z n) up
    (H n*N n) (β n) (G n)) C

theorem Probes.sub (a : Probes i W C N H β G D Z) {j : ℕ → ℕ}
    [∀ n, NeZero ((N ∘ j) n)] (h : Tendsto j atTop atTop) :
    Probes i W C (N ∘ j) (H ∘ j) (β ∘ j) (G ∘ j) (D ∘ j) (fun n => Z (j n)) :=
  ⟨a.family.sub h,a.odd,fun _ => a.pos _,a.grows.comp h,fun _ => a.witness _,a.bound.comp h⟩

theorem approximate (a : Family N H β G) (s : Tests N H β G)
    (w : Candidate f W) (o : Odd i) (l : ℕ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Z,
      Witness (force (N n) W (Nat.cast_nonneg l)) (H n) (N n/i) (β n) (G n) Z ∧
      score (force (N n) W (Nat.cast_nonneg l)) Z up (H n*N n) (β n) (G n) ≤
        optimum f + 7*ε + (3*G n+3*G n^2) := by
  obtain ⟨U,u,c⟩ := w.approach he
  filter_upwards [s i o l,recovery a u w.trace (Nat.cast_nonneg l) he] with n v e
  obtain ⟨Z,z⟩ := v _ (force_tame w.cone _ _)
  obtain ⟨P,p,b⟩ := e
  refine ⟨Z,z,(z.near P p).trans ?_⟩
  exact add_le_add (by linarith only [b,c]) le_rfl

theorem probes (he : sIh ≤ sIc) (w : Candidate f W) (o : Odd i) :
    ∃ N H : ℕ → ℕ, ∃ _ : ∀ n, NeZero (N n), ∃ β G D Z,
      Probes i W (optimum f) N H β G D Z := by
  obtain ⟨N,H,nz,β,G,a,s⟩ := supply he
  choose j h Z z b using fun l : ℕ =>
    ((eventually_ge_atTop l).and (approximate a s w o l (tol_pos l))).exists
  have t : Tendsto j atTop atTop := tendsto_atTop_mono h tendsto_id
  let sub : ∀ n, NeZero ((N ∘ j) n) := fun n => nz (j n)
  refine ⟨N ∘ j,H ∘ j,sub,β ∘ j,G ∘ j,fun l => (l:ℝ),Z,
    a.sub t,o,fun l => Nat.cast_nonneg l,tendsto_natCast_atTop_atTop,z,?_⟩
  have g : Tendsto (fun l => G (j l)) atTop (𝓝 0) := a.force.comp t
  have m := ((tol_limit.const_mul 7).const_add (optimum f)).add
    ((g.const_mul 3).add ((g.pow 2).const_mul 3))
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at m
  exact (Upper.of_limit m).mono (.of_forall b)

end
end DiamondDimerizationEntropy.Fast
