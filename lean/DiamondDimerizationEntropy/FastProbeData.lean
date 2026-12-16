module

public import DiamondDimerizationEntropy.FastProbes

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

namespace Probes

variable (a : Probes i W C N H β G D Z)

include a in
theorem tendency : Upper (fun n => raw (Z n) (N n/i) (β n)) 0 := by
  have h := DiamondBackground.rho_limit (fun n => in_J (a.family.bound n)) a.family.force
  have l := ((h.abs.add (a.family.force.const_mul 3)).div_const 2).add
    (a.family.background.abs.div_const 3)
  simp only [abs_zero,mul_zero,add_zero,zero_div] at l
  refine (Upper.of_limit l).mono (.of_forall fun n => ?_)
  apply add_le_add (a.witness n).test
  have c := (coord_mono (N n) (Nat.div_le_self (N n) i)).trans_eq (coord_one (N n))
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num :
    (0:ℝ) ≤ 3)) (coord_le _ _)).trans (mul_le_of_le_one_left (by positivity) c)

include a in
theorem loss :
    Upper (fun n => (force (N n) W (a.pos n)).cost ((Z n).b 0)) C := by
  exact a.bound.mono (.of_forall fun n =>
    le_add_of_nonneg_left ((a.witness n).field.nonneg (G n)))

include a in
theorem slab (w : Candidate f W) (k : ℕ) :
    Upper (fun n => account (Z n) (k*N n)) C := by
  apply (a.bound.add_small (a.family.correction k)).mono
  filter_upwards [a.family.many.eventually (eventually_ge_atTop k)] with n hn
  have v := (a.witness n).field
  have l := Nat.mul_le_mul_right (N n) hn
  have b := (abs_le.mp (adjust (cut v l) (G n))).2
  have d := ((force_tame w.cone (N n) (a.pos n)).cost _ v.free.base).1
  unfold score
  linarith only [b,excess_cut v l (G n),d]

include a in
theorem data (w : Candidate f W) (v : ∀ n, Lip 2 1 (V n))
    (p : ∀ n, Presents (N n) (H n*N n) (V n) (actual (Z n))) :
    LimitData i N H β Z V C :=
  ⟨a.family.many,a.family.div,a.odd,fun n => (a.witness n).field,v,p,a.tendency,a.slab w⟩

include a in
theorem matching (w : Candidate f W) (v : ∀ n, Lip 2 1 (V n))
    (p : ∀ n, Presents (N n) (H n*N n) (V n) (actual (Z n))) (u : Lip 2 1 U)
    (l : TendstoLocallyUniformly V U atTop) : Match U W :=
  forced_match (H := fun n => H n*N n) a.family.fine u w.lip w.cone v
    (pointwise l) p (fun n => (a.witness n).field.free.base) a.pos a.grows a.loss

end Probes

end
end DiamondDimerizationEntropy.Fast
