module

public import DiamondDimerizationEntropy.QuotientChart
public import DiamondDimerizationEntropy.DiamondGraphs
import Mathlib.Tactic.FinCases

/-!
An arbitrary finite translation quotient of a stacking pattern.
The three input coordinates of φ count horizontal shifts along e₁, e₂
and full repeats of the stacking word. The map need not be onto.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 PhysicalBoxes ClosedIce OpenRouting Rewire
noncomputable section

variable {G T : Type} [AddCommGroup G] (P : Pattern T) (φ : Cell →+ G)

def phase (k : Fin 4) : Equiv.Perm T := if k = 0 then P.step else Equiv.refl _

def delta (d : T) : Fin 4 → Cell
  | 0 => if P.carry d then e3 else 0
  | 1 => 0
  | 2 => if P.sign d then e1 else -e1
  | 3 => if P.sign d then e2 else -e2

theorem near (d : T) (k : Fin 4) : delta P d k ∈ cube 0 1 := by
  fin_cases k <;> cases P.carry d <;> cases P.sign d <;>
    simp [delta,e1,e2,e3,mem_cube] <;> split <;> decide

def wire : Routing (G × T) where
  toFun p := ((p.1.1 + φ (delta P p.1.2 p.2),phase P p.2 p.1.2),p.2)
  invFun p := ((p.1.1 - φ (delta P ((phase P p.2).symm p.1.2) p.2),
      (phase P p.2).symm p.1.2),p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem wire_apply (x : G) (d : T) (k : Fin 4) :
    wire P φ ((x,d),k) = ((x + φ (delta P d k),phase P k d),k) := rfl

def graphOf : SimpleGraph (Bool × G × T) := (network (wire P φ)).graph

theorem bonds (x y : G) (d t : T) :
    (graphOf P φ).Adj (false,x,d) (true,y,t) ↔
      ∃ k, y = x + φ (delta P d k) ∧ t = phase P k d := by
  constructor
  · rintro ⟨⟨⟨u,r⟩,k⟩,e|e⟩
    · exact (show true ≠ false by decide) (congrArg (fun p => p.1.1) e) |>.elim
    have a : (u,r) = (x,d) := congrArg (fun p => p.2.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
    exact ⟨k,Prod.mk.inj (congrArg (fun p => p.1.2) e.symm)⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨((x,d),k),Or.inr rfl⟩

def Distinct (P : Pattern T) : Prop :=
  ∀ d, Function.Injective (fun k => (delta P d k,phase P k d))

theorem ic_distinct : Distinct ic := by
  intro d k l
  cases d
  fin_cases k <;> fin_cases l <;> decide

theorem ih_distinct : Distinct ih := by
  intro d k l
  cases d <;> fin_cases k <;> fin_cases l <;> decide

theorem simple (a : Distinct P) (b : Embedded φ 1) : (network (wire P φ)).Simple := by
  have inj : Function.Injective (network (wire P φ)).ends := by
    rintro ⟨⟨x,d⟩,k⟩ ⟨⟨y,t⟩,l⟩ e
    have s : (x,d) = (y,t) := congrArg (fun p => p.2.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
    have r : (x + φ (delta P d k),phase P k d) = (x + φ (delta P d l),phase P l d) :=
      congrArg (fun p => p.1.2) e
    obtain ⟨i,j⟩ := Prod.mk.inj r
    have q := b (near P d k) (near P d l) (add_left_cancel i)
    have : k = l := a d (Prod.ext q j)
    rw [this]
  intro e f v w he hf
  rcases he with he|he <;> rcases hf with hf|hf
  · exact inj (he.trans hf.symm)
  · have h := (congrArg (fun x => x.1.1) he).trans (congrArg (fun x => x.2.1) hf).symm
    exact (show true ≠ false by decide) h |>.elim
  · have h := (congrArg (fun x => x.1.1) he).trans (congrArg (fun x => x.2.1) hf).symm
    exact (show true ≠ false by decide) h |>.elim
  exact inj (he.trans hf.symm)

def key (p : Slot (G × T)) := (p.1.2,p.2)

theorem transitive : Orbits (wire P φ) key := by
  rintro ⟨⟨x,d⟩,k⟩ ⟨⟨y,t⟩,l⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (d,k) = (t,l) from e)
  refine ⟨(Equiv.addRight (y-x)).prodCongr (Equiv.refl _),?_,?_⟩
  · rintro ⟨⟨a,r⟩,j⟩
    simp [act,wire_apply,Equiv.addRight,add_right_comm]
  simp [act,Equiv.addRight]

variable [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]

def rate : ℝ := Real.log (network (wire P φ)).count /
  (2 * (Fintype.card T : ℝ) * Fintype.card G)

theorem rate_eq (a : Distinct P) (b : Embedded φ 1) :
    Real.log (D (graphOf P φ)) / (Nat.card (Bool × G × T) : ℝ) = rate P φ := by
  rw [graphOf,Network.count_graph _ (simple P φ a b),rate,Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  push_cast
  congr 1
  ring

end
end DiamondDimerizationEntropy.Translation
