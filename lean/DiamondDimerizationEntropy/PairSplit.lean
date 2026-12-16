module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairSplit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairPort

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph

abbrev DoubleRow := Fin 4 → Fin 3

def lit (q : DoubleRow) : Row := fun i => decide (q i = 1)

def splitBit (v : Fin 3) (b : Bool) := if v = 1 then b else decide (v = 2)

def mixed (x y : Bool) : Fin 3 := ⟨x.toNat+y.toNat,by cases x <;> cases y <;> decide⟩

theorem mixed_split (v : Fin 3) (b : Bool) : mixed (splitBit v b) (splitBit v (!b)) = v := by
  revert v b
  decide +kernel

theorem mixed_active (x y : Row) : lit (fun i => mixed (x i) (y i)) = active x y := by
  funext i
  change decide (mixed (x i) (y i) = 1) = xor (x i) (y i)
  cases x i <;> cases y i <;> rfl

theorem valid_zero (q : DoubleRow) (sum : ∑ i, (q i).val = 2) : valid (lit q) 0 := by
  revert q
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem split_total (q : DoubleRow) (sum : ∑ i, (q i).val = 2)
    (d : Fin 3) (v : valid (lit q) d) (f : Row)
    (pf : ∀ i, lit q i = true → f (mate (lit q) d i) ≠ f i) :
    total (fun i => splitBit (q i) (f i)) = 1 := by
  revert q sum d v f pf
  decide +kernel

theorem split_ok (q : DoubleRow) (sum : ∑ i, (q i).val = 2)
    (d : Fin 3) (v : valid (lit q) d) (f : Row)
    (pf : ∀ i, lit q i = true → f (mate (lit q) d i) ≠ f i) :
    total (fun i => splitBit (q i) (f i)) = 1 ∧
    total (fun i => splitBit (q i) (!(f i))) = 1 ∧
    compatible (fun i => splitBit (q i) (f i)) (fun i => splitBit (q i) (!(f i))) d := by
  refine ⟨split_total q sum d v f pf, split_total q sum d v (fun i => !(f i)) ?_, ?_⟩
  · intro i hi
    simpa using pf i hi
  · unfold compatible
    rw [← mixed_active]
    simp only [mixed_split]
    refine ⟨v, fun i hi => ?_⟩
    have inv := valid_mate v
    have hm : lit q (mate (lit q) d i) = true := by
      apply (inv.2 _).mp
      rw [inv.1 i]
      exact ((inv.2 i).mpr hi).symm
    have ne := pf i hi
    simp only [lit,decide_eq_true_eq] at hi hm
    simpa only [splitBit,ite_eq_left hi,ite_eq_left hm] using ne

end DiamondDimerizationEntropy.PairGraph
