module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshPrimitive.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshCenter

/-! A bounded right inverse for horizontal divergence on the
rectangular torus, by averaging partial sums around each cycle. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {f : G → ℝ} {x : G} {u : ℝ}

def orbitAvg (n : ℕ) [NeZero n] (x : G) (f : G → ℝ) (p : G) :=
  𝔼 i : ZMod n, f (p-i.val • x)

def tube (n : ℕ) [NeZero n] (x : G) (f : G → ℝ) (p : G) :=
  𝔼 i : ZMod n, ∑ t ∈ range i.val, f (p-t • x)

theorem tube_diff (n : ℕ) [NeZero n] (x : G) (f : G → ℝ) (p : G) :
    diff x (tube n x f) p = f p - orbitAvg n x f p := by
  have e (i : ℕ) :
      (∑ t ∈ range i, f (p-t • x)) - (∑ t ∈ range i, f (p-x-t • x)) = f p - f (p-i • x) := by
    rw [← sum_sub_distrib]
    simpa [Nat.Ico_zero_eq_range,succ_nsmul,sub_add_eq_sub_sub,sub_right_comm p x]
      using tel_nat (fun k => f (p-k • x)) (Nat.zero_le i)
  simp only [diff,tube,← expect_sub_distrib,e]
  rw [expect_sub_distrib,Fintype.expect_const,orbitAvg]

theorem orbit_bound (n : ℕ) [NeZero n] (x : G) (hf : ∀ p, |f p| ≤ u) (p : G) :
    |orbitAvg n x f p| ≤ u :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _)

theorem tube_bound (n : ℕ) [NeZero n] (x : G) (hf : ∀ p, |f p| ≤ u) (p : G) :
    |tube n x f p| ≤ n*u := by
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun t _ => hf (p-t • x))).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ZMod.val_lt i).le) ((abs_nonneg _).trans (hf p))

variable {L N : ℕ} [NeZero L] [NeZero N]

theorem orbit_full (f : Space L N → ℝ) (p : Space L N) :
    orbitAvg (L*N) (Y L N) (orbitAvg N (X L N) f) p = 𝔼 z, f z := by
  have e : (𝔼 z, f (p-z)) = 𝔼 z, f z :=
    Fintype.expect_equiv (Equiv.subLeft p) _ _ (fun z => rfl)
  rw [← e,← univ_product_univ,expect_product,orbitAvg,expect_comm]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  congr 1
  ext <;> simp [X,Y,east,north,nsmul_eq_mul]

theorem primitive {f : Space L N → ℝ} (hf : ∀ p, |f p| ≤ u) (h : (𝔼 p, f p) = 0) :
    ∃ j q : Space L N → ℝ, (∀ p, |j p| ≤ u) ∧ (∀ p, |q p| ≤ u) ∧
      ∀ p, diff (X L N) j p + diff (Y L N) q p = f p / (↑(L*N):ℝ) := by
  let a := orbitAvg N (X L N) f
  let m : ℝ := ↑(L*N)
  have hm : 0 < m := Nat.cast_pos.mpr (NeZero.pos (L*N))
  refine ⟨fun p => tube N (X L N) f p / m,fun p => tube (L*N) (Y L N) a p / m,?_,?_,?_⟩
  · intro p
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm u m]
    exact (tube_bound N _ hf p).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left N (NeZero.pos L))) ((abs_nonneg _).trans (hf p)))
  · intro p
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm,mul_comm u m]
    exact tube_bound (L*N) _ (orbit_bound N _ hf) p
  intro p
  simp only [diff,← sub_div,← add_div]
  change (diff _ (tube N _ _) _ + diff _ (tube (L*N) _ _) _)/m = _
  rw [tube_diff,tube_diff,orbit_full,h,sub_zero,sub_add_cancel]

end
end DiamondDimerizationEntropy.Mesh
