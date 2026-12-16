module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridAnnulus.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCutoff
public import DiamondDimerizationEntropy.GridPlateau
public import DiamondDimerizationEntropy.FlowAnnulus

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open FlowHall Grid3 Finset
noncomputable section

def inner (D : Finset Cell) (l r : Cell) (n : ℕ) : Vertex D → ℝ :=
  lift D (taper l r (n+2))

def outer (D : Finset Cell) (l r : Cell) (n : ℕ) : Vertex D → ℝ :=
  fun v => 1 - lift D (taper (down l (5*(n+2))) (up r (5*(n+2))) (n+2)) v

private theorem lift_bounds (D : Finset Cell) (l r : Cell) {m : ℕ} (hm : 0 < m)
    (v : Vertex D) : 0 ≤ lift D (taper l r m) v ∧ lift D (taper l r m) v ≤ 1 := by
  rcases v with _ | ⟨x,i⟩
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨taper_nonneg l r m x.val,taper_le_one l r hm x.val⟩

theorem annulus (σ : Stack) (D : Finset Cell) (l r : Cell) (n : ℕ)
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) {k : ℕ} (hk : 1944 ≤ k) :
    Annulus (tail σ D) (head σ D) (block D l r 0) (block D l r (n+2))
      (block D l r (3*(n+2))) (block D l r (5*(n+2))) (block D l r (6*(n+2)))
      (inner D l r n) (outer D l r n) k n := by
  have hn : 0 < n+2 := by omega
  have mono : Monotone (block D l r) := fun _ _ e => packet_mono (pad_mono l r e)
  have eq : pad (down l (5*(n+2))) (up r (5*(n+2))) (n+2) = pad l r (6*(n+2)) := by
    rw [pad_add,show 5*(n+2)+(n+2) = 6*(n+2) by omega]
  have out := lift_bounds D (down l (5*(n+2))) (up r (5*(n+2))) hn
  refine ⟨mono (by omega),mono (by omega),mono (by omega),mono (by omega),
    fun v => (lift_bounds D l r hn v).1,fun v => (lift_bounds D l r hn v).2,
    fun v => sub_nonneg.mpr (out v).2,fun v => sub_le_self 1 (out v).1,
    ?_,fun v hv => lift_zero v hv,?_,?_,plateau σ D l r n h sub hk,by omega⟩
  · intro v hv
    rw [block,pad_zero] at hv
    exact lift_one hn v hv ((pad_mono l r (by omega : n+2 ≤ 6*(n+2))).trans sub)
  · intro v hv
    have e := lift_one (l := down l (5*(n+2))) (r := up r (5*(n+2))) hn v hv
      (by rw [eq]; exact sub)
    rw [outer,e,sub_self]
  · intro v hv
    have e := lift_zero (l := down l (5*(n+2))) (r := up r (5*(n+2))) (n := n+2) v
      (by rw [eq]; exact hv)
    rw [outer,e,sub_zero]

end
end DiamondDimerizationEntropy.GridIce
