module

/- Adapted from ice-residual-entropy/lean/IceEntropy/TileWiring.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PhysicalBoxes
public import DiamondDimerizationEntropy.NetworkCopies

/-! All outgoing bonds at an interior site agree with those of its small periodic copy. -/

@[expose] public section
namespace DiamondDimerizationEntropy.TileWiring
open PhysicalBoxes AxisTiling TorusGeometry NetworkCopies Layers

variable {D : Type*} (P : Pattern D)

private theorem offsets_apply (a b : ℕ) (d : D) (i : Fin 3) (x : ZMod a) (y : ZMod b) :
    offsets P a b d i (x,y) =
    (if i = 1 then (if P.sign d then x+1 else x-1) else x,
     if i = 2 then (if P.sign d then y+1 else y-1) else y) := by
  cases hs : P.sign d <;> fin_cases i <;>
    simp [offsets, hs, positive, negative, reverse, step, Equiv.addRight, sub_eq_add_neg]

theorem interior_agreement (u v w a b h : ℕ)
    [NeZero u] [NeZero v] [NeZero w] [NeZero a] [NeZero b] [NeZero h]
    (x : Site D (u*a) (v*b) (w*h)) (k : Fin 4)
    (hx : Interior D a b h (divide D u v w a b h x).2) :
    graph P (u*a) (v*b) (w*h) (x,k) =
      NetworkCopies.rename (divide D u v w a b h)
        (copies (Copies u v w) (graph P a b h)) (x,k) := by
  let f := divide D u v w a b h
  rw [rename_apply]
  apply (f.prodCongr (Equiv.refl (Fin 4))).injective
  simp only [Equiv.prodCongr_apply, f]
  rcases x with ⟨⟨t,d⟩,p,q⟩
  simp only [Interior,divide,Equiv.coe_fn_mk] at hx
  obtain ⟨ht,hp,hp',hq,hq'⟩ := hx
  have ht' := tiles_rotate t ((lt_iff_ne_last _).mpr ht)
  have xp := ztiles_add p ((lt_iff_ne_zlast _).mpr hp')
  have xm := ztiles_sub p ((zpos_iff_ne_zero _).mpr hp)
  have yp := ztiles_add q ((lt_iff_ne_zlast _).mpr hq')
  have ym := ztiles_sub q ((zpos_iff_ne_zero _).mpr hq)
  cases k using Fin.cases with
  | zero =>
    simp only [finRotate_apply] at ht'
    cases hs : P.carry d <;> simp [divide, copies_apply, graph, route, PhysicalBoxes.next, hs, ht']
  | succ i =>
    simp only [divide, Equiv.coe_fn_mk, copies_apply, graph, route, Fin.cases_succ, offsets_apply]
    cases hs : P.sign d <;> fin_cases i <;> simp [xp,xm,yp,ym]

end DiamondDimerizationEntropy.TileWiring
