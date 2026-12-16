module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneySockets.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyCube

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Grid3 GridIce PairGraph Finset
noncomputable section
variable {m : ℕ}

abbrev View (m : ℕ) := Side m → Side m → Side m → Bool → Fin 4 → Bool

def view (X : Bits) : View m :=
  fun x y z t i => X (socket diamond (atCell x y z,t) i)

def Consistent (v : View m) := ∀ x y z u w j i,
    src diamond i (atCell x y z) = atCell u w j → v x y z true i = v u w j false i

theorem realize (v : View m) (ok : Consistent v) :
    ∃ X : Bits, view X = v ∧ ∀ e ∉ edges diamond (cube 0 m), X e = false := by
  classical
  let P := fun (e : Wire) => (∃ (x y z : Side m) (t : Bool),
    socket diamond (atCell x y z,t) e.2 = e ∧ v x y z t e.2 = true)
  let X : Bits := fun e => decide (P e)
  have hv (e) : X e = true ↔ P e := decide_eq_true_iff
  refine ⟨X,?_,?_⟩
  · funext x y z t i
    apply Bool.eq_iff_iff.mpr
    simp only [view,hv,P,socket_snd]
    refine ⟨?_,fun h => ⟨x,y,z,t,rfl,h⟩⟩
    rintro ⟨u,w,j,r,e,g⟩
    have f : v u w j r i = v x y z t i := by
      cases r <;> cases t <;> simp only [socket,Prod.mk.injEq,ite_true,Bool.false_eq_true,
        ite_false,and_true] at e
      · have a := at_inj (a₁ := (u,w,j)) (a₂ := (x,y,z)) e
        obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj a |>.imp_right Prod.mk.inj
        rfl
      · exact (ok _ _ _ _ _ _ i e.symm).symm
      · exact ok _ _ _ _ _ _ i e
      · have a := at_inj (a₁ := (u,w,j)) (a₂ := (x,y,z)) (by
          simpa using congrArg (dst diamond i) e)
        obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj a |>.imp_right Prod.mk.inj
        rfl
    exact f ▸ g
  · intro e he
    cases hx : X e with
    | false => rfl
    | true =>
    exfalso
    obtain ⟨x,y,z,t,f,_⟩ := (hv _).mp hx
    exact he (f ▸ socket_mem diamond _ ((mem_nodes _ (atCell x y z,t)).mpr
      (at_mem _ _ _)) e.2)

theorem view_inj (X Y : Table diamond (cube 0 m)) (h : view (m:=m) X.val = view Y.val) :
    X = Y := by
  apply Subtype.ext
  funext e
  by_cases he : e ∈ edges diamond (cube 0 m)
  · obtain ⟨t,ht⟩ : ∃ t, (endAt diamond t e).1 ∈ cube 0 m := by
      rcases (mem_edges _ _ _).mp he with a|a
      · exact ⟨false,a⟩
      · exact ⟨true,a⟩
    obtain ⟨x,y,z,hc⟩ := at_surj _ ht
    have f : (atCell x y z,t) = endAt diamond t e := Prod.ext hc rfl
    have a := congrFun (congrFun (congrFun (congrFun (congrFun h x) y) z) t) e.2
    simpa only [view,f,socket_end] using a
  rw [X.property.2 _ he,Y.property.2 _ he]

end

end DiamondDimerizationEntropy.Honey
