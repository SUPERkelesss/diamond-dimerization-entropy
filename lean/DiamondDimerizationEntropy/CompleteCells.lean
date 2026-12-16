module

public import DiamondDimerizationEntropy.MatchingCount
public import DiamondDimerizationEntropy.GridIce
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
Why the choice of finite graphs matters. Keep any finite set of complete
two-atom cells of the infinite crystal and delete all edges leaving it.
Every stacking word then has exactly one perfect matching.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.CompleteCells
open Grid3 GridIce Finset
noncomputable section

variable (σ : Stack) (X : Finset Cell)
abbrev Atom (X : Finset Cell) := Bool × ↥X

def bond (v w : Atom X) : Prop :=
  v.1 = false ∧ w.1 = true ∧ ∃ k, w.2.val = dst σ k v.2.val

def graph : SimpleGraph (Atom X) where
  Adj v w := bond σ X v w ∨ bond σ X w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    rintro v (⟨h,e,_⟩ | ⟨h,e,_⟩) <;> simp_all

def mate (v : Atom X) : Atom X := (!v.1,v.2)

def trivialMatching : (graph σ X).Subgraph where
  verts := Set.univ
  Adj v w := w = mate X v
  adj_sub := by
    rintro ⟨s,x⟩ _ rfl
    cases s
    · exact Or.inl ⟨rfl,rfl,0,(dst_zero σ _).symm⟩
    exact Or.inr ⟨rfl,rfl,0,(dst_zero σ _).symm⟩
  edge_vert := fun _ => Set.mem_univ _
  symm := by
    constructor
    rintro v w rfl
    simp [mate]

theorem trivial_perfect : (trivialMatching σ X).IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v =>
    ⟨mate X v,rfl,fun _ e => e⟩

variable {σ X} {M : (graph σ X).Subgraph}

theorem permutation (h : M.IsPerfectMatching) :
    ∃ f : Equiv.Perm ↥X, ∀ x, M.Adj (false,x) (true,f x) := by
  have u := SimpleGraph.Subgraph.isPerfectMatching_iff.mp h
  have a (x : ↥X) : ∃ y, M.Adj (false,x) (true,y) := by
    obtain ⟨⟨s,y⟩,p,_⟩ := u (false,x)
    have t : s = true := by
      rcases M.adj_sub p with q|q
      · exact q.2.1
      exact (show false ≠ true by decide) q.2.1 |>.elim
    exact ⟨y,t ▸ p⟩
  choose f hf using a
  have inj : Function.Injective f := by
    intro x y e
    have c := M.adj_symm (hf x)
    rw [e] at c
    exact congrArg Prod.snd ((u _).unique c (M.adj_symm (hf y)))
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

private theorem preserves (f : Equiv.Perm ↥X) (w : ↥X → ℤ)
    (a : ∀ x, w x ≤ w (f x)) (x : ↥X) : w x = w (f x) := by
  by_contra e
  have h := sum_lt_sum (s := (univ : Finset ↥X)) (fun y _ => a y)
    ⟨x,mem_univ x,lt_of_le_of_ne (a x) e⟩
  exact h.ne (Equiv.sum_comp f w).symm

def rank (σ : Stack) (x : Cell) : ℤ :=
  if σ x.2.2 then x.1+x.2.1 else -(x.1+x.2.1)

private theorem moves (x : Cell) (k : Fin 4) :
    x.2.2 < (dst σ k x).2.2 ∨
    (x.2.2 = (dst σ k x).2.2 ∧ (x = dst σ k x ∨ rank σ x < rank σ (dst σ k x))) := by
  fin_cases k <;> cases hs : σ x.2.2 <;>
    simp [dst,off,e1,e2,e3,rank,hs]

theorem fixed (f : Equiv.Perm ↥X) (p : ∀ x, M.Adj (false,x) (true,f x)) :
    ∀ x, f x = x := by
  have step (x : ↥X) : x.val.2.2 < (f x).val.2.2 ∨
      (x.val.2.2 = (f x).val.2.2 ∧ (x.val = (f x).val ∨ rank σ x.val < rank σ (f x).val)) := by
    rcases M.adj_sub (p x) with ⟨_,_,k,hk⟩|h
    · change (f x).val = dst σ k x.val at hk
      rw [hk]
      exact moves _ _
    exact (show false ≠ true by decide) h.2.1 |>.elim
  have ht := preserves f (fun x => x.val.2.2) (fun x =>
    (step x).elim le_of_lt (fun h => h.1.le))
  have hor (x : ↥X) := ((step x).resolve_left (ht x).not_lt).2
  have hr := preserves f (fun x => rank σ x.val) (fun x =>
    (hor x).elim (fun e => le_of_eq (congrArg (rank σ) e)) le_of_lt)
  exact fun x => Subtype.ext ((hor x).resolve_right (hr x).not_lt).symm

theorem unique (h : M.IsPerfectMatching) : M = trivialMatching σ X := by
  obtain ⟨f,p⟩ := permutation h
  have a (v : Atom X) : M.Adj v (mate X v) := by
    rcases v with ⟨s,x⟩
    have b := p x
    rw [fixed f p] at b
    cases s
    · exact b
    exact M.adj_symm b
  apply SimpleGraph.Subgraph.ext
  · exact Set.ext fun v => ⟨fun _ => Set.mem_univ _,fun _ => h.2 v⟩
  funext v w
  apply propext
  change M.Adj v w ↔ w = mate X v
  exact ⟨fun b => (SimpleGraph.Subgraph.isPerfectMatching_iff.mp h v).unique b (a v),
    by rintro rfl; exact a v⟩

theorem count_one (σ : Stack) (X : Finset Cell) : D (graph σ X) = 1 := by
  rw [D,Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext ((unique a.property).trans (unique b.property).symm)⟩,
    ⟨⟨_,trivial_perfect σ X⟩⟩⟩

theorem zero_rate (σ : Stack) (X : Finset Cell) :
    Real.log (D (graph σ X)) / (Nat.card (Atom X) : ℝ) = 0 := by
  simp [count_one]

open Filter Topology

theorem open_limit (σ : Stack) :
    Tendsto (fun n => Nat.card (Atom (cube 0 n))) atTop atTop ∧
    Tendsto (fun n => Real.log (D (graph σ (cube 0 n))) /
      (Nat.card (Atom (cube 0 n)) : ℝ)) atTop (𝓝 0) := by
  constructor
  · apply tendsto_atTop_mono _ tendsto_id
    intro n
    simp only [id,Atom,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_coe,card_cube]
    have h : n ≤ 2*n+1 := by omega
    have e : 2*n+1 ≤ (2*n+1)^3 := Nat.le_self_pow (by decide) _
    omega
  simp only [zero_rate]
  exact tendsto_const_nhds

end
end DiamondDimerizationEntropy.CompleteCells
