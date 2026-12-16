module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenWord.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenSheets
public import DiamondDimerizationEntropy.ClosedMatching
public import DiamondDimerizationEntropy.SlabNorm

/-! Exact equality between the open transfer-matrix contraction of a
nonempty word and the count on the partially wired port graph. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenSheets
open Finset Layers OpenRouting FourierVertex ColorVertex
open TracePaths (transfer)
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}

def sheets (d : Fin (n+1) → Offsets Q) (x : Walk n Q) : ℝ :=
  ∏ i, localWeight ice (d i) (bottom x i) (top x i) (x.2.2.2 i)

omit [DecidableEq Q] in
private theorem legal_factor (d : Fin (n+1) → Offsets Q) (x : Walk n Q) :
    sheets d x = if Balanced (make d x) then 1 else 0 := by
  have check : ∀ z : Ports, (univ.filter fun i => z i).card = 1 ↔ PairGraph.total z = 1 := by
    decide +kernel
  have eq : sheets d x = ∏ a : Site n Q × Bool, ice (make d x a) := by
    simp only [sheets,localWeight,ClosedIce.weight,Fintype.prod_prod_type,Fintype.prod_bool,
      make, Bool.false_eq_true,ite_true,ite_false,prod_mul_distrib]
  rw [eq]
  simp only [ice,check,Fintype.prod_ite_zero,prod_const_one,OpenRouting.Balanced]
  congr 1

theorem walk_count (d : Fin (n+1) → Offsets Q) (T : Finset Q) (f : Mask Q → Mask Q → ℝ) :
    (∑ z : Filling (graph d) (wired n T), f (first z.val) (last z.val)) =
      ∑ x : Walk n Q, if ∀ p ∉ T, x.1 p = x.2.1 p then
        sheets d x * f x.1 x.2.1 else 0 := by
  let h := fun x : Walk n Q => Legal (graph d) (wired n T) (make d x)
  have eq (x : Walk n Q) :
      (if ∀ p ∉ T, x.1 p = x.2.1 p then sheets d x * f x.1 x.2.1 else 0) =
        if h x then f x.1 x.2.1 else 0 := by
    rw [legal_factor]
    have iff : h x ↔ OpenRouting.Balanced (make d x) ∧ ∀ p ∉ T, x.1 p = x.2.1 p :=
      and_congr_right fun _ => makes _ _ _
    split_ifs <;> first | rfl | exact one_mul _ | exact zero_mul _ | tauto
  simp_rw [eq]
  rw [← sum_filter]
  refine sum_bij (fun z _ => parse z.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    exact mem_filter.mpr ⟨mem_univ _,by unfold h; rw [make_parse]; exact z.property⟩
  · intro z _ y _ he
    apply Subtype.ext
    exact (make_parse d z).symm.trans ((congrArg (make d) he).trans (make_parse d y))
  intro x hx
  exact ⟨⟨make d x,(mem_filter.mp hx).2⟩,mem_univ _,parse_make _ _⟩

abbrev Slab (d : Offsets Q) (m : ℕ) := Filling (graph (n:=m) (fun _ => d)) (wired m univ)
def enter (d : Offsets Q) (m : ℕ) (x : Slab d m) := first x.val
def exit (d : Offsets Q) (m : ℕ) (x : Slab d m) := last x.val

theorem path_product (d : Offsets Q) (x y : Mask Q) (u : Fin n → Mask Q) :
    ∑ a : Fin (n+1) → Labels Q, sheets (fun _ => d) (x,y,u,a) =
      CycleTrace.pathWeight (TorusCount.matrix d) x y u := by
  let l : Fin (n+1) → Mask Q := Fin.cons x u
  let r : Fin (n+1) → Mask Q := Fin.snoc u y
  have e : ∑ a : Fin (n+1) → Labels Q, sheets (fun _ => d) (x,y,u,a) =
      ∏ i, transfer (localWeight ice d) (l i) (r i) :=
    (Fintype.prod_sum (fun i => localWeight ice d (l i) (r i))).symm
  rw [e,Fin.prod_univ_castSucc]
  simp only [TorusCount.matrix,CycleTrace.pathWeight,l,r,Fin.snoc_castSucc,Fin.snoc_last]

theorem homogeneous (d : Offsets Q) (n : ℕ) :
    FiniteLaw.counts (enter d n) (exit d n) = TorusCount.matrix d ^ (n+1) := by
  ext x y
  let test (u v : Mask Q) : ℝ := if u = x ∧ v = y then 1 else 0
  change (∑ z : Slab d n, test (first z.val) (last z.val)) = _
  rw [walk_count]
  simp only [Fintype.sum_prod_type,mem_univ,not_true_eq_false,IsEmpty.forall_iff,
    implies_true,ite_true,← sum_mul,path_product,← CycleTrace.pow_apply]
  simp [test,ite_and]

end
end DiamondDimerizationEntropy.OpenSheets
