module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowQuota.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fractional quotas from integral ones, by compactness with explicit
rounding error. Both ends of an edge may be the same vertex. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset Filter Topology
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (l r : E → V)

def receive (c x : E → ℝ) (v : V) :=
  ∑ e, ((if l e = v then x e else 0) + (if r e = v then c e-x e else 0))

def quota (d : V → ℝ) (c : E → ℝ) :=
  ∀ S : Finset V, ∑ v ∈ S, d v ≤ ∑ e, if l e ∈ S ∨ r e ∈ S then c e else 0

theorem total_receive (c x : E → ℝ) : ∑ v, receive l r c x v = ∑ e, c e := by
  unfold receive
  rw [sum_comm]
  simp [sum_add_distrib]

theorem quota.nonneg {d : V → ℝ} {c : E → ℝ}
    (hc : 0 ≤ c) (h : quota l r d c) (balance : ∑ v, d v = ∑ e, c e)
    (v : V) : 0 ≤ d v := by
  have lo := h (univ.erase v)
  have hi : ∑ e, (if l e ∈ univ.erase v ∨ r e ∈ univ.erase v then c e else 0) ≤ ∑ e, c e :=
    sum_le_sum fun e _ => by split <;> first | exact le_rfl | exact hc e
  have t := sum_erase_add _ d (mem_univ v)
  linarith

theorem receive_eq {d : V → ℝ} {c x : E → ℝ}
    (he : d ≤ receive l r c x) (balance : ∑ v, d v = ∑ e, c e) :
    receive l r c x = d := by
  have h : ∀ v ∈ (univ : Finset V), d v ≤ receive l r c x v := fun v _ => he v
  exact funext fun v => ((sum_eq_sum_iff_of_le h).mp
    (balance.trans (total_receive l r c x).symm) v (mem_univ v)).symm

omit [Fintype V] in
theorem scaled_quota {d : V → ℝ} {c : E → ℝ} (hd : 0 ≤ d)
    (h : quota l r d c) {s : ℝ} (hs : 0 < s) (S : Finset V) :
    ∑ v ∈ S, ⌊s*d v⌋₊ ≤ ∑ e, if l e ∈ S ∨ r e ∈ S then ⌈s*c e⌉₊ else 0 := by
  rw [← Nat.cast_le (α := ℝ),Nat.cast_sum,Nat.cast_sum]
  refine le_trans (sum_le_sum fun v _ => Nat.floor_le (mul_nonneg hs.le (hd v))) ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h S) hs.le).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun e _ => by split <;> simp [Nat.le_ceil]

omit [Fintype V] in
theorem lower_quota {d : V → ℝ} {c : E → ℝ} {s : ℝ} (hs : 0 < s) (x : E → ℕ)
    (b : ∀ e, x e ≤ ⌈s*c e⌉₊)
    (le : ∀ v, ⌊s*d v⌋₊ ≤ ∑ e, ((if l e = v then x e else 0) +
      (if r e = v then ⌈s*c e⌉₊ - x e else 0))) (v : V) :
    d v - 1/s ≤ receive l r (fun e => ↑⌈s*c e⌉₊ / s) (fun e => ↑(x e) / s) v := by
  have lo := (Nat.lt_floor_add_one (s*d v)).le
  have he := Nat.cast_le (α := ℝ) |>.mpr (le v)
  rw [Nat.cast_sum] at he
  apply le_trans (b := (↑⌊s*d v⌋₊:ℝ)/s)
  · rw [le_div_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
    linarith
  refine (div_le_div_of_nonneg_right he hs.le).trans_eq ?_
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_sub (b e)] <;> ring

theorem quota_limit {c : E → ℝ} {d : V → ℝ}
    (hc : 0 ≤ c) (balance : ∑ v, d v = ∑ e, c e)
    (sel : ∀ s : ℝ, 0 < s → ∃ x : E → ℕ, (∀ e, x e ≤ ⌈s*c e⌉₊) ∧
      ∀ v, ⌊s*d v⌋₊ ≤ ∑ e, ((if l e = v then x e else 0) +
        (if r e = v then ⌈s*c e⌉₊ - x e else 0))) :
    ∃ x : E → ℝ, 0 ≤ x ∧ x ≤ c ∧ receive l r c x = d := by
  let s (n : ℕ) := (n:ℝ)+1
  have pos n : 0 < s n := by unfold s; positivity
  choose x b le using fun n => sel (s n) (pos n)
  let C (n : ℕ) (e : E) := (↑⌈s n*c e⌉₊:ℝ) / s n
  let X (n : ℕ) (e : E) := (x n e:ℝ) / s n
  have eps : Tendsto (fun n => 1 / s n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lo (e) (n) : c e ≤ C n e := by
    unfold C
    rw [le_div_iff₀ (pos n),mul_comm]
    exact Nat.le_ceil _
  have hi (e) (n) : C n e ≤ c e + 1 / s n := by
    unfold C
    rw [div_le_iff₀ (pos n),add_mul (c e) _ (s n),div_mul_cancel₀ _ (pos n).ne',mul_comm (c e)]
    exact (Nat.ceil_lt_add_one (mul_nonneg (pos n).le (hc e))).le
  have tc (e) : Tendsto (fun n => C n e) atTop (𝓝 (c e)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using eps.const_add (c e)) (lo e) (hi e)
  have bnd (n) : X n ≤ C n :=
    fun e => div_le_div_of_nonneg_right (by exact_mod_cast b n e) (pos n).le
  have ok (n) : X n ∈ Set.Icc 0 (fun e => c e + 1) := by
    refine ⟨fun e => div_nonneg (Nat.cast_nonneg _) (pos n).le,fun e => ?_⟩
    exact ((bnd n e).trans (hi e n)).trans
      (add_le_add_right ((div_le_self one_pos.le (by simp [s]))) _)
  obtain ⟨y,hy,σ,hσ,ty⟩ := isCompact_Icc.tendsto_subseq ok
  have tX e := tendsto_pi_nhds.mp ty e
  have tC e := (tc e).comp hσ.tendsto_atTop
  refine ⟨y,hy.1,fun e => le_of_tendsto_of_tendsto' (tX e) (tC e) (fun n => bnd _ e),
    receive_eq l r ?_ balance⟩
  intro v
  have tR : Tendsto (fun n => receive l r (C (σ n)) (X (σ n)) v) atTop (𝓝 (receive l r c y v)) := by
    apply tendsto_finsetSum
    intro e _
    apply Tendsto.add
    · split <;> first | exact tX e | exact tendsto_const_nhds
    · split <;> first | exact (tC e).sub (tX e) | exact tendsto_const_nhds
  have te : Tendsto (fun n => d v - 1/s (σ n)) atTop (𝓝 (d v)) := by
    simpa only [sub_zero,Function.comp_apply] using (eps.comp hσ.tendsto_atTop).const_sub (d v)
  exact le_of_tendsto_of_tendsto' te tR fun n =>
    lower_quota l r (pos (σ n)) _ (b _) (le _) v

end

end DiamondDimerizationEntropy.FlowHall
