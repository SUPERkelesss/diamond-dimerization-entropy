module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridSample.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridSampleIso
public import DiamondDimerizationEntropy.GridSampleLines

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset FlowHall

variable {V E : Type} [Fintype E] [DecidableEq V]

theorem Chart.sub {l r : E → V} {w : Cell → Bool → V} {π : V → Cell} {D X : Finset Cell}
    (h : Chart l r w π D) (sub : X ⊆ D) : Chart l r w π X where
  loc x hx := h.loc x (sub hx)
  withinCell x hx := h.withinCell x (sub hx)
  across d hd x hx hy := h.across d hd x (sub hx) (sub hy)
  degree v hv := h.degree v (packet_mono sub hv)
  neighbor x hx := h.neighbor x (sub hx)

theorem sample [Fintype V] [DecidableEq E] (l r : E → V) {w : Cell → Bool → V}
    {π : V → Cell} {o : Cell} {n : ℕ} {A : Finset E} {k : ℕ}
    (h : Chart l r w π (cube o (n+2)))
    (inside : touch l r (packet w (cube o (n+1))) ⊆ A) (hk : 1944 ≤ k) :
    Sample l r (fun j => packet w (cube o (j+1))) A k n := by
  refine ⟨fun _ _ he => packet_mono (cube_mono o (Nat.succ_le_succ he)), ?_,inside,?_,?_,?_⟩
  · intro j hj e
    have move (a b : V) (he : linked l r a b) (ha : a ∈ packet w (cube o (j+1))) :
        b ∈ packet w (cube o (j+1+1)) := by
      obtain ⟨x,hx,i,rfl⟩ := mem_packet.mp ha
      obtain ⟨y,hy,g⟩ := h.neighbor x (cube_mono o (by omega : j+1 ≤ n+2) hx) i b he
      exact mem_packet.mpr ⟨y,cube_step hx hy,g⟩
    exact ⟨move _ _ ⟨e,Or.inl ⟨rfl,rfl⟩⟩,move _ _ ⟨e,Or.inr ⟨rfl,rfl⟩⟩⟩
  · intro D hd
    apply touch_card
    intro v hv
    exact (h.degree v (packet_mono (cube_mono o (by omega : n+1 ≤ n+2)) (hd hv))).trans
      (by omega)
  · intro D hd
    exact (sample_iso l r h D hd).trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (by omega : 8 ≤ k)) 3)
  · intro S
    exact (sample_lines l r h inside S).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))

end DiamondDimerizationEntropy.Grid3
