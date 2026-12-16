module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairDarts.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairVertical
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Trail Finset
noncomputable section
variable (σ : Stack) (D : Finset Cell) {q : Double} {d : Labels}

def darts := edges σ D ×ˢ (univ : Finset Bool)

def vertical := D ∪ D.image (src σ 3)

theorem darts_preserve (r : Routing σ D q d) :
    ∀ x ∈ darts σ D, turn σ D r x ∈ darts σ D := by
  intro x hx
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  change arc σ D q d x.2 x.1 ∈ edges σ D
  simp only [arc]
  split
  · exact socket_mem σ D (by assumption) _
  · exact (mem_product.mp hx).1

theorem darts_card : (darts σ D).card ≤ 16*D.card := by
  unfold darts edges
  rw [card_product]
  refine (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))).trans ?_
  simp only [card_product,card_univ,Fintype.card_fin,Fintype.card_bool]
  omega

theorem mem_vertical (x : Cell) : x ∈ vertical σ D ↔ (x,3) ∈ edges σ D := by
  rw [vertical,mem_union,mem_image,mem_edges]
  refine or_congr_right ⟨?_,fun h => ⟨_,h,src_dst σ _ _⟩⟩
  rintro ⟨y,hy,rfl⟩
  simpa using hy

theorem flux_sum (r : Routing σ D q d) (_b : Balanced σ D q) (n : ℕ) :
    2 * (∑ x ∈ vertical σ D, flux σ D r n (x,3)) =
      ∑ x ∈ darts σ D, (avg (turn σ D r) (rise q) n x)^2 := by
  have pair (e : Wire) :
      (∑ t : Bool, rise q (e,t) * smooth (turn σ D r) (rise q) n (e,t)) =
        if e.2 = 3 then 2 * flux σ D r n e else 0 := by
    rw [Fintype.sum_bool,flux_rev σ D r]
    change rise q (e,true) * flux σ D r n e + rise q (e,false) * -flux σ D r n e = _
    by_cases hq : q e = 1
    · by_cases hi : e.2 = 3 <;> simp [rise,hq,hi,two_mul]
    · simp [rise,hq,flux_off σ D r n e hq]
  rw [← intensity _ _ (darts_preserve σ D r),darts,sum_product]
  simp_rw [pair]
  rw [← sum_filter,mul_sum]
  refine sum_bij' (fun x _ => (x,3)) (fun e _ => e.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨(mem_vertical σ D x).mp hx,rfl⟩
  · rintro ⟨x,i⟩ he
    obtain ⟨hx,hi⟩ := mem_filter.mp he
    change i = 3 at hi
    subst i
    exact (mem_vertical σ D x).mpr hx
  · intro _ _; rfl
  · intro e he
    exact Prod.ext rfl (mem_filter.mp he).2.symm
  · intro _ _; rfl

end
end DiamondDimerizationEntropy.PairGraph
