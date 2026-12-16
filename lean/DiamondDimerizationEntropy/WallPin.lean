module

public import DiamondDimerizationEntropy.BlockAction
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow Filter Topology

def slope (a : Bool) : ℝ := if a then 1 else -1

def tilt (u : Prices m) (e : Wall m) (t : ℝ) (k : Ports m) :=
  (∑ v, if basePort v = k then u v else 0) +
  ∑ v, if outerPort v = k then t * slope (e v) else 0

def excess (a e : Wall m) : ℝ :=
  ∑ v, slope (e v) * ((a v).toNat - ((e v).toNat:ℝ))

def constant (e : Wall m) (t : ℝ) : ℝ :=
  t * ∑ v, slope (e v) * ((e v).toNat - (1:ℝ)/4)

theorem tilt_sum (u : Prices m) (e : Wall m) (t : ℝ) (g : Ports m → ℝ) :
    (∑ k ∈ allPorts m, tilt u e t k * g k) =
    (∑ v, u v * g (basePort v)) + t * ∑ v, slope (e v) * g (outerPort v) := by
  have b (v : Foot m) : basePort v ∈ allPorts m :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have a (v : Shell m) : outerPort v ∈ allPorts m :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  unfold tilt
  simp only [add_mul,sum_add_distrib,sum_mul]
  rw [sum_comm, sum_comm (s:=allPorts m) (f:=fun k v =>
    (if outerPort v = k then t * slope (e v) else 0) * g k)]
  simp only [ite_mul,zero_mul,sum_ite_eq,a,b,ite_true,mul_sum,mul_assoc]

theorem tilted (u : Prices m) (e : Wall m) (t : ℝ) :
    action (wiring m) (internal m) (allPorts m) (tilt u e t) =
      log (∑ X : Block m, exp (pairing u (floorFace X) + t * excess (wall X) e))
        - log (Fintype.card (Block m)) + constant e t := by
  apply eval_action
  intro X
  rw [tilt_sum u e t (fun k => flow X.val (bond k) - 1/4)]
  simp only [flow,base_bond,outer_bond,pairing,excess,constant,mul_sub,sum_sub_distrib]
  ring

theorem excess_lt (a e : Wall m) (h : a ≠ e) : excess a e < 0 := by
  have d : ∃ v, a v ≠ e v := by
    by_contra! p
    exact h (funext p)
  obtain ⟨v,hv⟩ := d
  apply sum_neg'
  · intro w _
    cases a w <;> cases e w <;> norm_num [slope]
  refine ⟨v,mem_univ _,?_⟩
  cases h₁ : a v <;> cases h₂ : e v <;> (first | exact (hv (h₁.trans h₂.symm)).elim | norm_num [slope])

theorem pin_limit (u : Prices m) (e : Wall m) :
    Tendsto (fun t : ℝ => ∑ X : Block m,
      exp (pairing u (floorFace X) + t * excess (wall X) e))
      atTop (𝓝 ((P m).mass e (field u))) := by
  rw [FiniteLaw.Window.mass,FiniteLaw.Window.event,sum_filter]
  refine tendsto_finsetSum _ (fun X _ => ?_)
  change Tendsto (fun t : ℝ => exp (_ + t * excess (wall X) e)) atTop
    (𝓝 (if wall X = e then field u (floorFace X) else 0))
  by_cases h : wall X = e
  · simp [h,excess,field]
  rw [ite_eq_right h]
  have g := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_mul_const_of_neg (excess_lt _ _ h)
  simpa only [Function.comp_apply,id_eq,mul_zero,exp_add] using
    (Real.tendsto_exp_atBot.comp g).const_mul (exp (pairing u (floorFace X)))

theorem pin_lower (u : Prices m) (e : Wall m) {c : ℝ}
    (h : ∀ t, c + constant e t ≤ action (wiring m) (internal m) (allPorts m) (tilt u e t)) :
    c ≤ fixedLog e u := by
  have low : exp (c + log (Fintype.card (Block m))) ≤ (P m).mass e (field u) := by
    refine ge_of_tendsto (pin_limit u e) (Eventually.of_forall fun t => ?_)
    have b := h t
    rw [tilted,add_le_add_iff_right,le_sub_iff_add_le] at b
    exact (le_log_iff_exp_le (sum_pos (fun _ _ => exp_pos _) univ_nonempty)).mp b
  unfold fixedLog
  exact le_sub_iff_add_le.mpr ((le_log_iff_exp_le ((exp_pos _).trans_le low)).mpr low)

namespace Partition
variable [Fintype I] [DecidableEq I] (B : Partition m d I)

theorem pinned {ε : ℝ} (hd : 0 < d) (good : GoodSize d ε)
    (u : Prices m) {G : Wire → ℝ} {e : Wall m} (h : Agrees G e)
    {H : I → ℝ} (rate : Rate (B.restrict G) H) :
    onBase G u - (∑ i, (vol d * bulkP 0 - H i)) -
      Fintype.card I * vol d * (rimFrac d + ε) ≤ fixedLog e u := by
  apply pin_lower
  intro t
  have l := B.pack.lower hd good (fun k _ => Packing.Covered.all (P:=B.pack) k.1.1)
    (all_exposed m) (tilt u e t) (B.sealed G) rate
  have a : (∑ k ∈ allPorts m, tilt u e t k * B.pack.current (B.restrict G) k) =
      onBase G u + constant e t := by
    rw [tilt_sum]
    simp only [B.current,onBase,constant,bond,Agrees] at h ⊢
    simp_rw [h]
  rw [a] at l
  linarith only [l]
end Partition

end
end DiamondDimerizationEntropy.Blocks
