module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowInteger.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowQuota
public import DiamondDimerizationEntropy.FlowOwner
public import DiamondDimerizationEntropy.FlowHall

public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset

private theorem nat_value {x : ℝ} (hx : 0 ≤ x) (hi : ∃ z : ℤ, x = z) :
    ∃ n : ℕ, (n : ℝ) = x := by
  obtain ⟨z,rfl⟩ := hi
  have hz : 0 ≤ z := by exact_mod_cast hx
  exact ⟨z.toNat,by exact_mod_cast Int.toNat_of_nonneg hz⟩

theorem integer {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (l r : E → V) (d : V → ℝ) (c : E → ℝ) (hc : 0 ≤ c)
    (balance : ∑ v, d v = ∑ e, c e) (h : quota l r d c)
    (hd : ∀ v, ∃ z : ℤ, d v = z) (hi : ∀ e, ∃ z : ℤ, c e = z) :
    ∃ x : E → ℝ, 0 ≤ x ∧ x ≤ c ∧ receive l r c x = d ∧ ∀ e, ∃ z : ℤ, x e = z := by
  choose D hD using fun v => nat_value (quota.nonneg l r hc h balance v) (hd v)
  choose C hC using fun e => nat_value (hc e) (hi e)
  have cut (S : Finset V) : ∑ v ∈ S, D v ≤ ∑ e, if l e ∈ S ∨ r e ∈ S then C e else 0 := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum, Nat.cast_sum]
    simpa only [apply_ite Nat.cast, Nat.cast_zero, hC, hD] using h S
  obtain ⟨f,inj,hit⟩ := slots l r D C cut
  obtain ⟨x,b,le⟩ := owner l r D C f inj hit
  refine ⟨fun e => (x e : ℝ),fun e => Nat.cast_nonneg _,fun e =>
    (Nat.cast_le.mpr (b e)).trans_eq (hC e),receive_eq l r ?_ balance,fun e => ⟨x e,by simp⟩⟩
  intro v
  have g := (Nat.cast_le (α := ℝ)).mpr (le v)
  rw [hD, Nat.cast_sum] at g
  refine g.trans_eq (sum_congr rfl fun e _ => ?_)
  split_ifs <;> simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_sub (b e),hC]

end DiamondDimerizationEntropy.FlowHall
