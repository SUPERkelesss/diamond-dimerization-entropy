import DiamondDimerizationEntropy
import Lean

/-!
Check the public statements against the original count and normalization.
The module-wise scan adapts the audit from ice-residual-entropy/lean/Audit.lean.
It runs after library elaboration, outside the proof modules.
-/

open DiamondDimerizationEntropy

example {V : Type} (G : SimpleGraph V) :
    D G = Nat.card {M : G.Subgraph // M.IsPerfectMatching} := rfl

example : ThermodynamicLimit.entropy PhysicalBoxes.ic <
    ThermodynamicLimit.entropy PhysicalBoxes.ih :=
  ThermodynamicLimit.sIc_lt_sIh

open Filter Topology in
example :
    ∃ s_h s_c : ℝ, s_h > s_c ∧ ∀ A B H : ℕ → ℕ,
      Tendsto A atTop atTop → Tendsto B atTop atTop → Tendsto H atTop atTop →
      Tendsto (fun n =>
        Real.log (Nat.card {M : (Diamond.hexagonal (A n) (B n) (H n)).Subgraph //
          M.IsPerfectMatching}) / ((4 * A n * B n * H n : ℕ) : ℝ)) atTop (𝓝 s_h) ∧
      Tendsto (fun n =>
        Real.log (Nat.card {M : (Diamond.cubic (A n) (B n) (H n)).Subgraph //
          M.IsPerfectMatching}) / ((4 * A n * B n * H n : ℕ) : ℝ)) atTop (𝓝 s_c) :=
  Diamond.strict_matching_entropy

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let library := env.header.moduleNames.filter (`DiamondDimerizationEntropy).isPrefixOf
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    unless (`DiamondDimerizationEntropy).isPrefixOf env.header.moduleNames[i.toNat]! do
      continue
    for ax in ← collectAxioms name do
      unless permitted.contains ax do throwError m!"Unexpected axiom {ax} in {name}"
    declarations := declarations + 1
    if info.isTheorem then theorems := theorems + 1
  if theorems == 0 then throwError "No local theorems found"
  logInfo m!"Library audit passed for {declarations} declarations ({theorems} theorems) in {library.size} modules."
