module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsRecovery.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsLocalPrice
public import DiamondDimerizationEntropy.FlowOptimum

/-! An entropy recovery bound with exact fractional means. The error
depends only on the oscillation relative to the distance from the
faces, and is independent of every price, including boundary prices. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce FlowHall
noncomputable section

variable {σ : Stack} {D : Finset Cell} {d : ℕ}

def FeasibleBlock (F : LocalField σ D) :=
  Fits (tail σ D) (head σ D) (budget D 1) 0 1 F

theorem feasible_iff {F : Wire → ℝ} :
    FeasibleBlock (restrictFlow σ D F) ↔
      (∀ e ∈ edges σ D, 0 ≤ F e ∧ F e ≤ 1) ∧ Law σ D 1 F := by
  rw [law_iff,FeasibleBlock,Fits]
  exact ⟨fun h => ⟨fun e he => ⟨h.1 ⟨e,he⟩,h.2.1 ⟨e,he⟩⟩,h.2.2⟩,
    fun h => ⟨fun e => (h.1 _ e.property).1,fun e => (h.1 _ e.property).2,h.2⟩⟩

theorem feasible_flat {a : Tilt} (ha : a ∈ domain) :
    FeasibleBlock (flat a : LocalField σ D) :=
  (feasible_iff (F := fun e => a e.2)).mpr
    ⟨fun e _ => ha.1 e.2,fun _ _ => ⟨ha.2,ha.2⟩⟩

theorem FeasibleBlock.table {F : LocalField σ D} (hf : FeasibleBlock F)
    (bits : ∀ e, F e = 0 ∨ F e = 1) :
    ∃ X : Table σ D, marks X.val = F := by
  let X : Bits := fun e => if h : e ∈ edges σ D then decide (F ⟨e,h⟩ = 1) else false
  have me : (marks X : LocalField σ D) = F := by
    funext e
    obtain ⟨e,he⟩ := e
    simp only [marks,restrictFlow,flow,X,dite_eq_left he]
    rcases bits ⟨e,he⟩ with z|o
    · simp [z]
    · simp [o]
  have good : FeasibleBlock (restrictFlow σ D (flow X)) := by
    change FeasibleBlock (marks X : LocalField σ D)
    rwa [me]
  exact ⟨⟨X,(legal_iff σ D _).mpr (feasible_iff.mp good).2,
    fun e he => dite_eq_right he⟩,me⟩

/-- The zero-entropy lower bound uses just integer feasibility. -/
theorem FeasibleBlock.price {F : LocalField σ D} (hf : FeasibleBlock F) (L : Price σ D) :
    L F ≤ logBlock L := by
  obtain ⟨Y,hy,bits,le⟩ := maximize _ _ _ hf (budget_int D ⟨1,by norm_num⟩) L
  obtain ⟨X,hx⟩ := FeasibleBlock.table hy bits
  rw [← hx] at le
  apply le.trans
  rw [logBlock,Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)]
  exact single_le_sum (f := fun Y : Table σ D => Real.exp (L (marks Y.val)))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ X)

theorem FeasibleBlock.residual {a : Tilt} (ha : a ∈ domain) {t : ℝ} (ht : 0 < t)
    {F : LocalField σ D} (hf : FeasibleBlock F)
    (low : ∀ e, (1-t)*a e.val.2 ≤ F e)
    (high : ∀ e, F e ≤ (1-t)*a e.val.2 + t) :
    ∃ G : LocalField σ D, FeasibleBlock G ∧ F = (1-t) • flat a + t • G := by
  let G := t⁻¹ • (F - (1-t) • flat a)
  have eq : F = (1-t) • flat a + t • G := by
    rw [show G = _ from rfl,smul_inv_smul₀ ht.ne',add_sub_cancel]
  refine ⟨G,⟨fun e => ?_,fun e => ?_,?_⟩,eq⟩
  · exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr (low e))
  · change t⁻¹ * (F e - (1-t)*a e.val.2) ≤ 1
    rw [inv_mul_le_iff₀ ht,mul_one]
    linarith only [high e]
  · let A := divergence (tail σ D) (head σ D)
    have p : A (flat a) = budget D 1 := (feasible_flat ha).2.2
    have q : A F = budget D 1 := hf.2.2
    change A G = budget D 1
    rw [show G = _ from rfl,map_smul,map_sub,map_smul,p,q,sub_smul,one_smul,sub_sub_cancel,
      inv_smul_smul₀ ht.ne']

theorem recovery {a : Tilt} (ha : a ∈ domain) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    {F : LocalField diamond (cube 0 d)} (hf : FeasibleBlock F)
    (low : ∀ e, (1-t)*a e.val.2 ≤ F e)
    (high : ∀ e, F e ≤ (1-t)*a e.val.2 + t)
    (L : Price diamond (cube 0 d)) :
    (1-t) * (vol d * entropy a) + L F ≤ logBlock L := by
  obtain ⟨G,hG,eq⟩ := hf.residual ha ht low high
  have z := mul_le_mul_of_nonneg_left (flat_lower ha L) (sub_nonneg.mpr ht')
  have y := mul_le_mul_of_nonneg_left (hG.price L) ht.le
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [z,y]

theorem uniform_recovery {a : Tilt} (ha : a ∈ domain) {t δ : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (gap : ∀ i, δ ≤ a i ∧ a i ≤ 1-δ)
    {F : LocalField diamond (cube 0 d)} (hf : FeasibleBlock F)
    (near : ∀ e, |F e - a e.val.2| ≤ t*δ)
    (L : Price diamond (cube 0 d)) :
    (1-t) * (vol d * entropy a) + L F ≤ logBlock L := by
  refine recovery ha ht ht' hf ?_ ?_ L
  · intro e
    linarith only [(abs_le.mp (near e)).1, mul_le_mul_of_nonneg_left (gap e.val.2).1 ht.le]
  intro e
  linarith only [(abs_le.mp (near e)).2, mul_le_mul_of_nonneg_left (gap e.val.2).2 ht.le]

end
end DiamondDimerizationEntropy.PairGraph
