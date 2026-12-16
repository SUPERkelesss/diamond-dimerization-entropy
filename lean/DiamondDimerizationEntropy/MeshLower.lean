module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshLower.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshMargin

/-! The lifted periodic trial has the desired mesh value up to the
small entropy discount and the change of the bottom potential by one
mesh step. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset
open PairGraph (entropy domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {σ : ℕ → Bool} {U : Flow G}
  {P R d T : ℕ} {η δ r L : ℝ}

def fee (x y : G) (σ : ℕ → Bool) (d : ℕ) (U : Flow G) (r : ℝ) (k : ℕ) (p : Raw) :=
  charge (reference x y σ d U k p) + r*bulkP 0

theorem fee_cycle (c : Chart x y P) (σ : ℕ → Bool) (d : ℕ) (U : Flow G) (r : ℝ) (k : ℕ) :
    Cycle P (fee x y σ d U r k) := by
  intro v p
  rw [fee,fee,reference,reference,c.cycle]

private theorem margin_bounds {z δ : ℝ} (h : |z-1/2| ≤ 1/2-δ) : δ ≤ z ∧ z ≤ 1-δ := by
  rw [abs_le] at h
  constructor <;> linarith

theorem Sealed.earns (a : Sealed x y (width d) σ T U) (g : U.Smooth x y T η)
    (gap : U.Margin σ T δ) (hr : 0 < r) (hr' : r ≤ 1)
    (small : 32*width d*η ≤ r*δ) (R : ℕ) :
    Earns (stretch d σ) T R d (paint x y σ d T U) (fee x y σ d U r) := by
  intro i v
  let z := reference x y σ d U (level i v) (pos (stretch d σ) i v)
  have mem : z ∈ domain := by
    unfold z reference
    rw [strip_iff.mp (strip_level i v)]
    exact a.ok _ i.1.isLt _
  right
  refine ⟨z,mem,r,δ,hr,hr',?_,fun u b j => (a.close_tile g i u v b j).trans small,?_⟩
  · intro j
    unfold z reference
    rw [strip_iff.mp (strip_level i v)]
    exact margin_bounds (gap _ i.1.isLt _ j)
  change bulkP 0 - (charge z + r*bulkP 0) ≤ _
  rw [charge]
  linarith only [mul_le_mul_of_nonneg_left (PairGraph.entropy_max mem) hr.le]

variable [Fintype G]

theorem fee_amount (c : Chart x y P) (hp : 0 < P) (σ : ℕ → Bool)
    (d T : ℕ) (U : Flow G) (r : ℝ) :
    amount d T P (fee x y σ d U r) =
      (∑ t ∈ range T, 𝔼 z, charge (U.row σ t z)) + T*(r*bulkP 0) := by
  have e (t : ℕ) :
      (𝔼 k ∈ strip d t, 𝔼 p ∈ square P, fee x y σ d U r k p) =
        (𝔼 z, charge (U.row σ t z)) + r*bulkP 0 := by
    refine (expect_congr rfl fun k hk => ?_).trans (expect_const (strip_ne d t) _)
    simp only [fee,reference,strip_iff.mp hk,expect_add_distrib,expect_const (square_ne hp)]
    rw [c.mean hp (stretch d σ) (k+1) (fun z => charge (U.row σ t z))]
  simp only [amount,e,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]

theorem pair_gain {b g : G → ℝ} (hb : ∀ z, |b z| ≤ 1) (hg : Grad x y L g) :
    (𝔼 z, g z*b z) ≤ (𝔼 z, g z*pair x b z) + L := by
  have e : (𝔼 z, g z*b (z+x)) = 𝔼 z, g (z-x)*b z :=
    Fintype.expect_equiv (Equiv.addRight x) _ _ (fun z => by simp)
  have t : (𝔼 z, g z*b z) - 𝔼 z, g (z-x)*b z ≤ L := by
    rw [← expect_sub_distrib]
    refine expect_le univ_nonempty fun z _ => ?_
    rw [← sub_mul]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((hb z).trans (by norm_num))).trans
      (hg.back _ _ (.inl rfl))
  simp only [pair,← mul_div_assoc,mul_add,← expect_div,expect_add_distrib,e]
  linarith only [t,hg.nonneg]

theorem lower (c : Chart x y (R*width d)) (hR : 0 < R) (ht : 0 < T)
    (a : Sealed x y (width d) σ T U) (sm : U.Smooth x y T η)
    (gap : U.Margin σ T δ) (hδ : 0 < δ) (hr : 0 < r) (hr' : r ≤ 1)
    (small : 32*width d*η ≤ r*δ) (fine : 22*width d*η ≤ δ/2)
    {g : G → ℝ} (hg : Grad x y L g) :
    ∃ X f, Trial (stretch d σ) (T*width d) (R*width d) X ∧
      (∀ k p b j, |X k p b j-1/2| ≤ 1/2-δ/2) ∧
      Earns (stretch d σ) T R d X f ∧ (∀ k < T*width d, Cycle (R*width d) (f k)) ∧
      U.value σ T g ≤ pairing x y (R*width d) g X - amount d T (R*width d) f +
        L + T*(r*bulkP 0) := by
  refine ⟨_,_,a.trial sm ht c gap hδ fine,a.slack sm ht gap fine,a.earns sm gap hr hr' small R,
    fun k _ => fee_cycle c _ _ _ _ k,?_⟩
  have hp := Nat.mul_pos hR (Nat.succ_pos (2*d))
  have eq : pairing x y (R*width d) g (paint x y σ d T U) = 𝔼 z, g z * pair x (U.b 0) z := by
    simpa only [pairing,a.paint_bottom,coord_zero] using
      c.mean hp σ 0 (fun z => g z * pair x (U.b 0) z)
  rw [Flow.value,fee_amount c hp,eq]
  linarith only [pair_gain a.base hg]

end
end DiamondDimerizationEntropy.Mesh
