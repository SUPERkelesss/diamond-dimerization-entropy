module

public import DiamondDimerizationEntropy.ThermodynamicLimit
public import DiamondDimerizationEntropy.MatchingCount

@[expose] public section
namespace DiamondDimerizationEntropy.Diamond
open PhysicalBoxes TorusGeometry ClosedIce Layers BoxRates Filter Topology
noncomputable section

variable {a b h : ℕ}

theorem route_simple {I T : Type*} (n : Equiv.Perm I) (d : I → Offsets T)
    (hn : ∀ i, n i ≠ i) (hd : ∀ i u, Function.Injective (fun k => d i k u)) :
    (network (route n d)).Simple := by
  have inj : Function.Injective (network (route n d)).ends := by
    rintro ⟨⟨i,u⟩,k⟩ ⟨⟨j,v⟩,l⟩ e
    have h : (i,u) = (j,v) := congrArg (fun x => x.2.2) e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have p : (route n d ((i,u),k)).1 = (route n d ((i,u),l)).1 :=
      congrArg (fun x => x.1.2) e
    cases k using Fin.cases <;> cases l using Fin.cases <;>
      simp only [route,Equiv.coe_fn_mk,Fin.cases_zero,Fin.cases_succ,Prod.mk.injEq] at p ⊢
    · exact (hn i p.1).elim
    · exact (hn i p.1.symm).elim
    exact ⟨trivial,congrArg Fin.succ (hd i u p.2)⟩
  intro e f v w he hf
  rcases he with he|he <;> rcases hf with hf|hf
  · exact inj (he.trans hf.symm)
  · have h := (congrArg (fun x => x.1.1) he).trans (congrArg (fun x => x.2.1) hf).symm
    exact (show true ≠ false by decide) h |>.elim
  · have h := (congrArg (fun x => x.1.1) he).trans (congrArg (fun x => x.2.1) hf).symm
    exact (show true ≠ false by decide) h |>.elim
  exact inj (he.trans hf.symm)

theorem step_injective (ha : 1 < a) (hb : 1 < b) : Function.Injective (step a b) := by
  let : Fact (1 < a) := ⟨ha⟩
  let : Fact (1 < b) := ⟨hb⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [step] at h ⊢
  · exact zero_ne_one (α := ZMod a) (congrArg Prod.fst h)
  exact zero_ne_one (α := ZMod b) (congrArg Prod.snd h)

theorem simple {T : Type*} (P : Pattern T) (ha : 1 < a) (hb : 1 < b)
    (hv : ∀ i, next P h i ≠ i) : (network (graph P a b h)).Simple := by
  apply route_simple _ _ hv
  intro i u k l e
  apply step_injective ha hb
  simp only [offsets] at e
  split at e
  · exact add_left_cancel (show u+step a b k = u+step a b l from e)
  simpa [negative,reverse,positive,Equiv.addRight] using e

theorem ic_step (hh : 1 < h) (i : Fin h × Unit) : next ic h i ≠ i := by
  match h with
  | 0 | 1 => omega
  | n+2 =>
    intro e
    have q : finRotate (n+2) i.1 = i.1 := congrArg Prod.fst e
    rw [finRotate_apply] at q
    have a : (1 : Fin (n+2)) = 0 := add_left_cancel (q.trans (add_zero _).symm)
    exact one_ne_zero a

theorem ih_step (i : Fin h × Bool) : next ih h i ≠ i := by
  intro e
  have q : (!i.2) = i.2 := congrArg Prod.snd e
  cases i.2 <;> simp_all

end
end DiamondDimerizationEntropy.Diamond
