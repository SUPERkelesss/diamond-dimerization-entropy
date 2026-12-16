module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BoxRates.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PhysicalBoxes
public import DiamondDimerizationEntropy.NetworkCopies
public import DiamondDimerizationEntropy.TorusRates

/-! Per-vertex log counts for boxes of repeated stacking patterns. -/

@[expose] public section
namespace DiamondDimerizationEntropy.BoxRates
open PhysicalBoxes ClosedIce TorusGeometry TorusCount TorusRates NetworkCopies
noncomputable section

variable {D : Type*} [Fintype D] [DecidableEq D]

def rate (P : Pattern D) (a b h : ℕ) : ℝ :=
  if ha : a = 0 then 0 else if hb : b = 0 then 0 else
    letI : NeZero a := ⟨ha⟩
    letI : NeZero b := ⟨hb⟩
    Real.log (network (graph P a b h)).count / (2 * (Fintype.card D : ℝ) * a * b * h)

theorem rate_eq (P : Pattern D) (a b h : ℕ) [NeZero a] [NeZero b] :
    rate P a b h =
      Real.log (network (graph P a b h)).count / (2 * (Fintype.card D : ℝ) * a * b * h) := by
  rw [rate,dite_eq_right (NeZero.ne a),dite_eq_right (NeZero.ne b)]

def forgetUnit (a b h : ℕ) : Site Unit a b h ≃ Fin h × Q a b where
  toFun x := (x.1.1,x.2)
  invFun x := ((x.1,()),x.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem ic_graph (a b r : ℕ) :
    graph ic a b (r+1) = rename (forgetUnit a b (r+1)) (cubic (positive a b) r) := by
  apply Equiv.ext
  rintro ⟨⟨⟨i,⟨⟩⟩,p⟩,k⟩
  cases k using Fin.cases <;> rfl

theorem ih_graph (a b r : ℕ) :
    graph ih a b (r+1) = hexagonal (positive a b) r := by
  apply Equiv.ext
  rintro ⟨⟨⟨i,s⟩,p⟩,k⟩
  cases s <;> cases k using Fin.cases <;> rfl

theorem ic_rate (a b r : ℕ) [NeZero a] [NeZero b] :
    rate ic a b (r+1) = cubicRate (positive a b) r := by
  rw [rate_eq,ic_graph,count_rename,cubicRate,volume]
  simp only [Q,Fintype.card_prod,ZMod.card,Fintype.card_unit]
  push_cast
  ring

theorem ih_rate (a b r : ℕ) [NeZero a] [NeZero b] :
    rate ih a b (r+1) = hexRate (positive a b) r := by
  rw [rate_eq,ih_graph,hexRate,volume]
  simp only [Q,Fintype.card_prod,ZMod.card,Fintype.card_bool]
  push_cast
  ring

end
end DiamondDimerizationEntropy.BoxRates
