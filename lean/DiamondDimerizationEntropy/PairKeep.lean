module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairKeep.lean
   (H. Chen's ice project, December 2026). -/

public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Logic.Function.Basic

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph

def Paint {α : Type} (a b : α → α) (f : α → Bool) : Prop :=
  (∀ x, a x ≠ x → f (a x) ≠ f x) ∧ ∀ x, b x ≠ x → f (b x) ≠ f x

def Keeps {α : Type} (a b : α → α) (D : Set α) (f g : α → Bool) : Prop :=
  ∀ S : Set α, Disjoint S D → (∀ x ∈ S, a x ∈ S) → (∀ x ∈ S, b x ∈ S) →
    ∀ x ∈ S, g x = f x

theorem preserve {α : Type} {a b u v : α → α} {D : Set α} {f g : α → Bool}
    (h : ∀ x ∉ D, a x = u x ∧ b x = v x)
    (hu : Function.Involutive u) (hv : Function.Involutive v)
    (pf : Paint a b f) (pg : Paint u v g) : ∃ w, Paint u v w ∧ Keeps a b D f w := by
  classical
  let T : Set α := {x | ∃ S : Set α, Disjoint S D ∧ (∀ y ∈ S, a y ∈ S) ∧
    (∀ y ∈ S, b y ∈ S) ∧ x ∈ S}
  have agree (x : α) (hx : x ∈ T) : a x = u x ∧ b x = v x := by
    obtain ⟨S,hd,_,_,hs⟩ := hx
    exact h x (Set.disjoint_left.mp hd hs)
  have closed (x : α) (hx : x ∈ T) : a x ∈ T ∧ b x ∈ T := by
    obtain ⟨S,hd,ha,hb,hs⟩ := hx
    exact ⟨⟨S,hd,ha,hb,ha x hs⟩,⟨S,hd,ha,hb,hb x hs⟩⟩
  let w := fun x => if x ∈ T then f x else g x
  have edge (c d : α → α) (inv : Function.Involutive d)
      (eq : ∀ x ∈ T, c x = d x) (cl : ∀ x ∈ T, c x ∈ T)
      (p : ∀ x, c x ≠ x → f (c x) ≠ f x) (q : ∀ x, d x ≠ x → g (d x) ≠ g x)
      (x : α) (ne : d x ≠ x) : w (d x) ≠ w x := by
    have step (y : α) (hy : y ∈ T) : d y ∈ T := (eq y hy) ▸ cl y hy
    by_cases hx : x ∈ T
    · unfold w
      rw [ite_eq_left (step x hx),ite_eq_left hx,← eq x hx]
      exact p x ((eq x hx).trans_ne ne)
    · have hy : d x ∉ T := fun ht => hx (inv x ▸ step (d x) ht)
      unfold w
      rw [ite_eq_right hy,ite_eq_right hx]
      exact q x ne
  refine ⟨w,⟨edge a u hu (fun x hx => (agree x hx).1) (fun x hx => (closed x hx).1) pf.1 pg.1,
    edge b v hv (fun x hx => (agree x hx).2) (fun x hx => (closed x hx).2) pf.2 pg.2⟩,?_⟩
  exact fun S hd ha hb x hx => ite_eq_left (show x ∈ T from ⟨S,hd,ha,hb,hx⟩)

theorem recover {α : Type} {a b : α → α} {D : Set α} {f f' g : α → Bool}
    (pf : Paint a b f) (pf' : Paint a b f') (eq : ∀ x ∈ D, f x = f' x)
    (k : Keeps a b D f g) (k' : Keeps a b D f' g) : f = f' := by
  let S := {x | f x ≠ f' x}
  have dis : Disjoint S D := Set.disjoint_left.mpr fun x hx hd => hx (eq x hd)
  have closed (c : α → α) (p : ∀ x, c x ≠ x → f (c x) ≠ f x)
      (q : ∀ x, c x ≠ x → f' (c x) ≠ f' x) (x : α) (hx : x ∈ S) : c x ∈ S := by
    by_cases he : c x = x
    · exact he.symm ▸ hx
    have bit : ∀ s t r : Bool, s ≠ r → t ≠ r → s = t := by decide
    intro h
    exact hx (bit _ _ (f (c x)) (p x he).symm (by rw [h]; exact (q x he).symm))
  have ha := closed a pf.1 pf'.1
  have hb := closed b pf.2 pf'.2
  funext x
  by_contra hx
  exact hx ((k S dis ha hb x hx).symm.trans (k' S dis ha hb x hx))

end DiamondDimerizationEntropy.PairGraph
