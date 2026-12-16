module

public import DiamondDimerizationEntropy.BlockPorts
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow Filter Topology

abbrev Prices (m : ℕ) := Foot m → ℝ

def pairing (u : Prices m) (y : Face m) :=
  ∑ v, u v * ((y v).toNat - (1:ℝ)/4)
def field (u : Prices m) (y : Face m) := exp (pairing u y)

theorem field_pos (u : Prices m) (y : Face m) : 0 < field u y := exp_pos _

def freeLog (u : Prices m) :=
  log ((P m).full (field u)) - log (Fintype.card (Block m))

def fixedLog (e : Wall m) (u : Prices m) :=
  log ((P m).mass e (field u)) - log (Fintype.card (Block m))

def onBase (G : Wire → ℝ) (u : Prices m) :=
  ∑ v, u v * (G (bond (basePort v)) - 1/4)

def Agrees (G : Wire → ℝ) (e : Wall m) :=
  ∀ v, G (bond (outerPort v)) = ((e v).toNat:ℝ)

theorem eval_action (t : Finset (Ports m)) (g : Ports m → ℝ) (c : ℝ)
    (f : Block m → ℝ)
    (hf : ∀ X : Block m, (∑ k ∈ t, g k * (flow X.val (bond k) - 1/4)) = f X + c) :
    action (wiring m) (internal m) t g =
      log (∑ X : Block m, exp (f X)) - log (Fintype.card (Block m)) + c := by
  let q := ∑ k ∈ t, g k * (1/4)
  have hg (X : Block m) : reward t g (asRows m X).val = f X + (c + q) := by
    have a := hf X
    simp only [mul_sub,sum_sub_distrib] at a
    change (∑ k ∈ t, g k * flow X.val (bond k)) = _
    rw [← add_assoc,← a,sub_add_cancel]
  have r : raw (wiring m) (internal m) t g =
      (∑ X : Block m, exp (f X)) * exp (c+q) := by
    rw [raw,count,← Equiv.sum_comp (asRows m),sum_mul]
    exact sum_congr rfl fun X _ => by rw [hg,exp_add]
  have s : raw (wiring m) (internal m) t 0 = Fintype.card (Block m) := by
    rw [raw,count,← Equiv.sum_comp (asRows m)]
    simp [reward]
  rw [action,r,s,log_mul (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne' (exp_pos _).ne',
    log_exp]
  unfold q; ring

def lift (u : Prices m) (k : Ports m) : ℝ :=
  Function.extend basePort u (fun _ => 0) k

theorem lifted (u : Prices m) (v : Foot m) : lift u (basePort v) = u v :=
  base_inj.extend_apply _ _ _

theorem lift_sum (u : Prices m) (f : Ports m → ℝ) :
    ∑ k ∈ basePorts m, lift u k * f k = ∑ v, u v * f (basePort v) := by
  rw [basePorts,sum_image base_inj.injOn]
  simp only [lifted]

theorem lift_action (u : Prices m) :
    action (wiring m) (internal m) (basePorts m) (lift u) = freeLog u := by
  have h := eval_action (basePorts m) (lift u) 0 (fun X => pairing u (floorFace X))
  rw [freeLog]
  refine (h ?_).trans (add_zero _)
  intro X
  rw [lift_sum u (fun k => flow X.val (bond k) - 1/4),add_zero]
  simp only [pairing,flow,base_bond]

theorem submod (u v : Prices m) :
    freeLog (u ⊓ v) + freeLog (u ⊔ v) ≤ freeLog u + freeLog v := by
  have side : ∀ k ∈ basePorts m, k.1.2 = true := by
    intro k hk
    obtain ⟨w,_,rfl⟩ := mem_image.mp hk
    rfl
  have a : lift (u ⊓ v) = lift u ⊓ lift v := by
    funext k
    by_cases h : ∃ p, basePort p = k
    · obtain ⟨p,rfl⟩ := h; simp [lifted]
    simp [lift,Function.extend,h]
  have b : lift (u ⊔ v) = lift u ⊔ lift v := by
    funext k
    by_cases h : ∃ p, basePort p = k
    · obtain ⟨p,rfl⟩ := h; simp [lifted]
    simp [lift,Function.extend,h]
  simp only [← lift_action,a,b]
  exact OpenRouting.submod (base_exposed m) side (lift u) (lift v)

end
end DiamondDimerizationEntropy.Blocks
