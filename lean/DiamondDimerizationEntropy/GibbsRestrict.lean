module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsRestrict.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairMarginal

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

def shift (o : Cell) (X : Bits) : Bits := fun e => X (o+e.1,e.2)

def clip (D : Finset Cell) (X : Bits) : Bits :=
  fun e => if e ∈ edges diamond D then X e else false

def piece (d : ℕ) (o : Cell) (X : Bits) := clip (cube 0 d) (shift o X)

private theorem translated (d : ℕ) (o x : Cell) : o+x ∈ cube o d ↔ x ∈ cube 0 d := by
  simp only [mem_cube,Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
    add_sub_cancel_left,sub_zero]

theorem piece_sample {D : Finset Cell} {d : ℕ} {o : Cell} {X : Bits}
    (h : cube o d ⊆ D) (s : Sample diamond D X) :
    Sample diamond (cube 0 d) (piece d o X) := by
  refine ⟨?_,fun e he => by simp only [piece,clip,he,ite_false]⟩
  intro v hv
  have eq : row diamond (piece d o X) v = row diamond X (o+v.1,v.2) := by
    funext i
    simp only [row,Function.comp_apply,piece,clip,socket_mem diamond _ hv i,ite_true,shift]
    cases ht : v.2 <;> simp [socket,ht,src,diamond,add_sub_assoc]
  rw [eq]
  exact s.1 _ ((mem_nodes D _).mpr (h ((translated d o _).mpr ((mem_nodes _ _).mp hv))))

theorem piece_eq (d : ℕ) (o : Cell) (X : Bits) {x : Cell} (hx : x ∈ cube 0 d) (i : Fin 4) :
    piece d o X (x,i) = X (o+x,i) := by
  simp [piece,clip,shift,hx]

theorem piece_energy (d : ℕ) (o : Cell) (X : Bits) (h : Tilt) :
    energy (cube 0 d) h (piece d o X) = energy (cube o d) h X := by
  unfold energy
  refine sum_bij' (fun x _ => o+x) (fun y _ => y-o) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (translated d o x).mpr hx
  · intro y hy
    exact (translated d o _).mp (by simpa using hy)
  · intro x _; simp
  · intro y _; simp
  · intro x hx
    simp only [flow,piece_eq d o X hx]

end
end DiamondDimerizationEntropy.PairGraph
