module

public import DiamondDimerizationEntropy.DiamondSimple

@[expose] public section
namespace DiamondDimerizationEntropy.Diamond
open PhysicalBoxes TorusGeometry ClosedIce Layers BoxRates Filter Topology
noncomputable section

variable {a b h : ℕ}

/-- A conventional fundamental domain of 2h layers for both structures.
Each point of the horizontal torus has one atom of each color per layer. -/
abbrev CubicSites (a b h : ℕ) := Bool × Site Unit a b (2*h)
abbrev HexSites (a b h : ℕ) := Bool × Site Bool a b h

def cubic (a b h : ℕ) : SimpleGraph (CubicSites a b h) :=
  (network (graph ic a b (2*h))).graph

def hexagonal (a b h : ℕ) : SimpleGraph (HexSites a b h) :=
  (network (graph ih a b h)).graph

/-- Exactly one bond to the next layer, and three to the same layer
with offsets 0, σ e₁, σ e₂. -/
theorem bonds {T : Type*} (P : Pattern T) (v w : Fin h × T) (x y : Q a b) :
    (network (graph P a b h)).graph.Adj (false,v,x) (true,w,y) ↔
    (w = next P h v ∧ y = x) ∨
      (w = v ∧ ∃ k : Fin 3, y = offsets P a b v.2 k x) := by
  constructor
  · rintro ⟨⟨⟨i,u⟩,k⟩,e|e⟩
    · exact (show true ≠ false by decide) (congrArg (fun p => p.1.1) e) |>.elim
    have r : (i,u) = (v,x) := congrArg (fun p => p.2.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj r
    have t : (w,y) = (graph P a b h ((i,u),k)).1 :=
      congrArg (fun p => p.1.2) e.symm
    cases k using Fin.cases with
    | zero => exact Or.inl (Prod.mk.inj t)
    | succ j =>
      have d : (w,y) = (i,offsets P a b i.2 j u) := t
      exact Or.inr ⟨(Prod.mk.inj d).1,j,(Prod.mk.inj d).2⟩
  rintro (⟨q,d⟩|⟨q,k,d⟩)
  · subst w y
    exact ⟨((v,x),0),Or.inr rfl⟩
  subst w y
  exact ⟨((v,x),k.succ),Or.inr rfl⟩

/-- N in log D(G)/N. -/
def atoms (a b h : ℕ) : ℕ := 4*a*b*h

theorem atom_counts (a b h : ℕ) [NeZero a] [NeZero b] :
    Nat.card (CubicSites a b h) = atoms a b h ∧ Nat.card (HexSites a b h) = atoms a b h := by
  simp only [CubicSites,HexSites,Site,Q,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit,ZMod.card,atoms]
  constructor <;> ring

theorem count_cubic (ha : 1 < a) (hb : 1 < b) (hh : 0 < h) [NeZero a] [NeZero b] :
    D (cubic a b h) = (network (graph ic a b (2*h))).count :=
  Network.count_graph _ (simple ic ha hb (ic_step (by omega : 1 < 2*h)))

theorem count_hexagonal (ha : 1 < a) (hb : 1 < b) (h : ℕ) [NeZero a] [NeZero b] :
    D (hexagonal a b h) = (network (graph ih a b h)).count :=
  Network.count_graph _ (simple ih ha hb ih_step)

theorem graph_rates (ha : 1 < a) (hb : 1 < b) (hh : 0 < h) :
    Real.log (D (hexagonal a b h)) / (atoms a b h : ℝ) = rate ih a b h ∧
    Real.log (D (cubic a b h)) / (atoms a b h : ℝ) = rate ic a b (2*h) := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  rw [count_hexagonal ha hb,count_cubic ha hb hh,rate_eq,rate_eq,atoms,
    Fintype.card_bool,Fintype.card_unit]
  push_cast
  constructor <;> ring

theorem count_pos (ha : 1 < a) (hb : 1 < b) (hh : 0 < h) :
    0 < D (hexagonal a b h) ∧ 0 < D (cubic a b h) := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  rw [count_hexagonal ha hb,count_cubic ha hb hh]
  exact ⟨ClosedIce.count_pos _,ClosedIce.count_pos _⟩

end
end DiamondDimerizationEntropy.Diamond
