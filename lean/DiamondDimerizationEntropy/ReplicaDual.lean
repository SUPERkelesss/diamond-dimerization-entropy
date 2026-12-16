module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaDual.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaCorrelation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A price on the missing conservation equation for a cut wire.
The inequality is uniform in the activities on all other free stubs. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset Real
noncomputable section

private theorem capacity {a b c d z : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (corr : a*d ≤ b*c)
    (h : ∀ r : ℝ, 0 < r → z ≤ a/r + b + c + d*r) :
    z ≤ 2*(b+c) := by
  by_contra! hn
  let q := z - (b+c)
  have hq : b+c < q := by unfold q; linarith
  have pos : 0 < q := (add_nonneg hb hc).trans_lt hq
  have bound (r : ℝ) (hr : 0 < r) : (q-d*r)*r ≤ a := by
    apply (le_div_iff₀ hr).mp
    unfold q
    linarith [h r hr]
  rcases hd.eq_or_lt with e|p
  · have ta : 0 ≤ a :=
      le_trans (by rw [← e,zero_mul,sub_zero,mul_one]; exact pos.le) (bound 1 one_pos)
    have w := bound ((a+1)/q) (div_pos (by linarith) pos)
    rw [← e,zero_mul,sub_zero,mul_div_cancel₀ _ pos.ne'] at w
    linarith
  have w := bound (q/(2*d)) (by positivity)
  have aux : q^2 ≤ 4*a*d := by
    have u : d*(q/(2*d)) = q/2 := by field_simp
    rw [u,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*d)] at w
    linarith
  nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < q+(b+c) by linarith), sq_nonneg (b-c)]

def defect (x y : Bool) : ℝ := x.toNat + (y.toNat : ℝ) - 1

variable {Ω ι : Type*} [Fintype Ω] {b : Ω → ι → Bool}
  {T : Ω → ℝ} {s : Finset ι} {i j : ι}

theorem Positive.price (p : Positive b T s) (nn : ∀ x, 0 ≤ T x)
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) {z : ℝ}
    (h : ∀ t : ℝ, z ≤ ∑ x, T x * exp (t * defect (b x i) (b x j))) :
    z ≤ 2 * ∑ x, T x * cross (b x i) (b x j) := by
  rw [wire_mass]
  refine capacity (joint_nonneg nn _ _) (joint_nonneg nn _ _) (joint_nonneg nn _ _)
    (p.correlation hi hj ne) ?_
  intro r hr
  have ht := h (log r)
  rw [split_joint b T i j (fun x y => exp (log r * defect x y))] at ht
  norm_num [defect,exp_neg,exp_log hr,div_eq_mul_inv] at ht ⊢
  exact ht

theorem Positive.tilt (p : Positive b T s)
    (hi : i ∈ s) (hj : j ∈ s) (t : ℝ) :
    Positive b (fun x => T x * exp (t * defect (b x i) (b x j))) s := by
  classical
  have w := (p.weight hi (fun u => exp (t*((u.toNat : ℝ)-1)))
    (fun _ => (exp_pos _).le)).weight hj (fun u => exp (t*u.toNat))
      (fun _ => (exp_pos _).le)
  convert w using 1
  funext x
  rw [mul_assoc,← exp_add]
  unfold defect
  ring_nf

end
end DiamondDimerizationEntropy.Replica
