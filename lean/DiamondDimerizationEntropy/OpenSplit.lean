module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenSplit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenPacking
public import DiamondDimerizationEntropy.TorusCount

/-! Bijection for a cut packing. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Grid3 ColorVertex ClosedIce FourierVertex Finset SurfaceBlocks
open GridIce (diamond)
open PairGraph (total)
open scoped Classical
noncomputable section

variable {N I : Type} {r : Routing N} {w : Finset (Slot N)} {d : ℕ}

theorem weight_ne {x : N → Ports} [Fintype N] (h : weight ice x ≠ 0) (a : N) :
    total (x a) = 1 := by
  have eq : ∀ v : Ports, (univ.filter fun i => v i).card = 1 ↔ total v = 1 := by
    decide +kernel
  by_contra hn
  exact h (prod_eq_zero (mem_univ a) (show ice (x a) = 0 from
    ite_eq_right ((eq (x a)).not.mpr hn)))

instance fillingNonempty [Fintype N] [DecidableEq N] : Nonempty (Filling r w) := by
  have pos : 0 < partition r ice := by
    rw [partition_ice_eq_count]
    exact Nat.cast_pos.mpr (TorusCount.count_pos r)
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  obtain ⟨l,h⟩ := mul_ne_zero_iff.mp hx
  let y : State N := fun v => if v.2 then send r x v.1 else x v.1
  refine ⟨⟨y,?_,fun p _ => ?_⟩⟩
  · rintro ⟨a,_|_⟩
    · exact weight_ne l a
    exact weight_ne h a
  change x p.1 p.2 = send r x (r p).1 (r p).2
  rw [send_apply,Prod.mk.eta,Equiv.symm_apply_apply]

namespace Packing
variable (P : Packing d I r w)

def divide (x : Filling r P.kept) : Sample d I P.Exterior :=
  (P.outsideOf x,fun i => (rowEquiv diamond _).symm ⟨P.localRows x.val i,P.coherent x i⟩)

def assemble (x : Sample d I P.Exterior) : Filling r P.kept :=
  ⟨P.joinRows x.1.val (fun i => rows (x.2 i)),P.join_legal x.1 _ (fun i => rows_consistent (x.2 i))⟩

theorem divide_assemble (x : Sample d I P.Exterior) :
    P.divide (P.assemble x) = x := by
  apply Prod.ext
  · apply Subtype.ext
    funext a
    change P.clip (P.joinRows x.1.val (fun i => rows (x.2 i))) a = x.1.val a
    by_cases h : P.Inside a.1
    · rw [clip,ite_eq_left h]
      exact (x.1.property.1 a h).symm
    rw [clip,ite_eq_right h,P.join_out _ _ _ h]
  funext i
  apply (rowEquiv diamond (cube 0 d)).injective
  simp only [divide,Equiv.apply_symm_apply]
  exact Subtype.ext (P.fetch x.1.val (fun i => rows (x.2 i)) i)

theorem assemble_divide (x : Filling r P.kept) :
    P.assemble (P.divide x) = x := by
  have eq (i : I) : rows ((P.divide x).2 i) = P.localRows x.val i :=
    congrArg Subtype.val ((rowEquiv diamond (cube 0 d)).apply_symm_apply
      ⟨P.localRows x.val i,P.coherent x i⟩)
  apply Subtype.ext
  funext a k
  change P.joinRows (P.clip x.val) (fun i => rows ((P.divide x).2 i)) a k = x.val a k
  rcases a with ⟨n,s⟩
  by_cases h : P.Inside n
  · obtain ⟨⟨i,v⟩,rfl⟩ := h
    rw [join_in,eq,localRows,Equiv.apply_symm_apply]
  rw [P.join_out _ _ _ h,clip,ite_eq_right h]

def equivalence : Sample d I P.Exterior ≃ Filling r P.kept where
  toFun := P.assemble
  invFun := P.divide
  left_inv := P.divide_assemble
  right_inv := P.assemble_divide

variable [Fintype N] [DecidableEq N]

instance exteriorFintype : Fintype P.Exterior := Fintype.ofFinite _

instance exteriorNonempty : Nonempty P.Exterior :=
  ⟨P.outsideOf (Classical.choice inferInstance)⟩

end Packing
end
end DiamondDimerizationEntropy.OpenRouting
