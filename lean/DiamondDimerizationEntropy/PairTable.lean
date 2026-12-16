module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairTable.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairBoard
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
variable (σ : Stack) (D : Finset Cell)

abbrev Table := {X // Sample σ D X}

private def encode (X : Table σ D) (e : ↥(edges σ D)) := X.val e.val

private theorem encode_injective : Function.Injective (encode σ D) := by
  intro X Y eq
  apply Subtype.ext
  funext e
  by_cases he : e ∈ edges σ D
  · exact congrFun eq ⟨e,he⟩
  · exact (X.property.2 e he).trans (Y.property.2 e he).symm

instance tableFinite : Finite (Table σ D) :=
  Finite.of_injective _ (encode_injective σ D)

noncomputable instance tableFintype : Fintype (Table σ D) := Fintype.ofFinite _

instance tableNonempty : Nonempty (Table σ D) := by
  let X : Bits := fun e => if e ∈ edges σ D then decide (e.2 < 1) else false
  refine ⟨⟨X,?_,fun e he => by simp only [X,he,ite_false]⟩⟩
  intro v hv
  have eq : row σ X v = fun i => decide (i < 1) := by
    funext i
    change (if socket σ v i ∈ edges σ D then decide (i < 1) else false) = _
    rw [ite_eq_left_iff]
    exact fun hn => (hn (socket_mem σ D hv i)).elim
  rw [eq]
  decide +kernel

theorem table_card : Fintype.card (Table σ D) ≤ 2 ^ (edges σ D).card := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (encode_injective σ D)

end DiamondDimerizationEntropy.PairGraph
