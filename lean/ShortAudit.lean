import ShortStrict
import Lean

/-! The concrete statement is the one in scripts/audit_library.lean.
Follow kernel constants through all project modules, including private
helpers, to distinguish imports from proof dependencies. -/
open DiamondDimerizationEntropy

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
  ShortStrict.strict_matching_entropy

open Lean

private partial def visit (env : Environment) (project : Environment → Name → Bool)
    (n : Name) : StateM NameSet Unit := do
  if !(project env n) || (← get).contains n then return
  modify (·.insert n)
  let some c := env.checked.get.find? n | return
  let walk := fun (e : Expr) => e.getUsedConstants.forM (visit env project)
  walk c.type
  match c with
  | .thmInfo t => walk t.value
  | .defnInfo t => walk t.value
  | .opaqueInfo t => walk t.value
  | .inductInfo t => t.ctors.forM (visit env project)
  | _ => pure ()

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let project := fun (e : Environment) (n : Name) => Id.run do
    let some i := e.getModuleIdxFor? n | return false
    let m := e.header.moduleNames[i.toNat]!
    return (`DiamondDimerizationEntropy).isPrefixOf m || [`ShortStrict, `ShortLeast, `ShortCurrent].contains m
  let walk := fun (root : Name) => ((visit env project root).run {}).2
  let root := ``ShortStrict.strict_matching_entropy
  let seen := walk root
  let old := walk ``Diamond.strict_matching_entropy
  for must in [``Fast.attain, ``Cylinder.contact, ``ShortLeast.exists_least,
      ``ShortCurrent.same_current, ``Diamond.joint_limits] do
    unless seen.contains must do throwError m!"Missing expected dependency {must}"
  for excluded in [``Diamond.strict_matching_entropy, ``ThermodynamicLimit.sIc_lt_sIh,
      ``DimerPlane.impossible, ``DimerPlane.Solved.unique, ``Cylinder.unique,
      ``Patch.order, ``Cylinder.vanish, ``Cylinder.density_zero] do
    unless old.contains excluded do throwError m!"Control proof does not use {excluded}"
    if seen.contains excluded then throwError m!"New proof uses {excluded}"
  unless seen.contains ``Cylinder.avoid_level do throwError "Expected the null-line lemma"
  let mut count : Nat := 0
  let mut weighted : Nat := 0
  let mut common : Nat := 0
  let mut before : Nat := 0
  for n in seen do
    if project env n then
      count := count+1
      let some i := env.getModuleIdxFor? n | continue
      if env.header.moduleNames[i.toNat]! == `DiamondDimerizationEntropy.WeightedSquare &&
          n != ``Cylinder.avoid_level then
        throwError m!"Unexpected WeightedSquare dependency {n}"
  for n in old do
    before := before+1
    if seen.contains n then common := common+1
    let some i := env.getModuleIdxFor? n | continue
    if env.header.moduleNames[i.toNat]! == `DiamondDimerizationEntropy.WeightedSquare then
      weighted := weighted+1
  if weighted == 0 then throwError "Missing control dependencies on WeightedSquare"
  for ax in ← collectAxioms root do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError m!"Unexpected axiom {ax}"
  logInfo m!"Project declarations: original {before}, alternate {count}, common {common}."
  logInfo m!"Passed. WeightedSquare dependencies: {weighted} in original, only avoid_level in alternate."
