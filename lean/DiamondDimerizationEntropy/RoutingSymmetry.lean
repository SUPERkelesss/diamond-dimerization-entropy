module

public import DiamondDimerizationEntropy.ClosedMatching
public import DiamondDimerizationEntropy.NetworkCopies

/-!
Moving source and target cells together. For disjoint copies and changes of
coordinates we transport transitivity in each prescribed class of edges.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Rewire
open ClosedIce OpenRouting NetworkCopies Finset
noncomputable section
variable {N M C : Type} {e : Routing N}

def act (f : Equiv.Perm N) (p : Slot N) := (f p.1,p.2)

def Symmetry (e : Routing N) (f : Equiv.Perm N) :=
  ∀ p, e (act f p) = act f (e p)

def Orbits (e : Routing N) (key : Slot N → C) :=
  ∀ p q, key p = key q → ∃ f, Symmetry e f ∧ act f p = q

theorem Orbits.copies {key : Slot N → C} (h : Orbits e key) (J : Type) :
    Orbits (NetworkCopies.copies J e) (fun p => key (p.1.2,p.2)) := by
  classical
  rintro ⟨⟨i,x⟩,k⟩ ⟨⟨j,y⟩,l⟩ hxy
  obtain ⟨f,a,b⟩ := h (x,k) (y,l) hxy
  refine ⟨(Equiv.swap i j).prodCongr f,?_,?_⟩
  · rintro ⟨⟨d,n⟩,r⟩
    exact congrArg (fun z : Slot N => (((Equiv.swap i j) d,z.1),z.2)) (a (n,r))
  · change (((Equiv.swap i j) i,f x),k) = ((j,y),l)
    rw [Equiv.swap_apply_left]
    exact congrArg (fun z : Slot N => ((j,z.1),z.2)) b

theorem Orbits.rename {key : Slot N → C} (h : Orbits e key) (r : M ≃ N) :
    Orbits (NetworkCopies.rename r e) (fun p => key (r p.1,p.2)) := by
  rintro ⟨x,k⟩ ⟨y,l⟩ hxy
  obtain ⟨f,a,b⟩ := h (r x,k) (r y,l) hxy
  let u := r.trans (f.trans r.symm)
  refine ⟨u,?_,?_⟩
  · rintro ⟨n,t⟩
    have eq : e (f (r n),t) = act f (e (r n,t)) := a (r n,t)
    simp only [act,u,Equiv.trans_apply,rename_apply,Equiv.apply_symm_apply,eq]
  have eq := congrArg (fun z : Slot N => (r.symm z.1,z.2)) b
  simpa only [act,u,Equiv.trans_apply,Equiv.symm_apply_apply] using eq

variable [Fintype N] [DecidableEq N]

def pull {f : Equiv.Perm N} (a : Symmetry e f) (x : Full e) : Full e :=
  ⟨fun v => x.val (f v.1,v.2),fun v => x.property.1 _,by
    intro p _
    have eq := x.property.2 (act f p) (mem_univ _)
    rw [Linked,a p] at eq
    exact eq⟩

omit [DecidableEq N] in
theorem pull_bij {f : Equiv.Perm N} (a : Symmetry e f) : Function.Bijective (pull a) := by
  suffices hi : Function.Injective (pull a) from ⟨hi,Finite.surjective_of_injective hi⟩
  intro x y eq
  apply Subtype.ext
  funext v
  rcases v with ⟨v,s⟩
  obtain ⟨u,rfl⟩ := f.surjective v
  exact congrFun (congrArg Subtype.val eq) (u,s)

theorem Orbits.equal {key : Slot N → C} (h : Orbits e key) (p q : Slot N)
    (k : key p = key q) :
    (∑ x : Full e, ((bondMark e x p).toNat : ℝ)) =
    ∑ x : Full e, ((bondMark e x q).toNat : ℝ) := by
  obtain ⟨f,a,rfl⟩ := h p q k
  rw [← Equiv.sum_comp (Equiv.ofBijective (pull a) (pull_bij a))
    (fun x : Full e => ((bondMark e x p).toNat : ℝ))]
  rfl

end
end DiamondDimerizationEntropy.Rewire
