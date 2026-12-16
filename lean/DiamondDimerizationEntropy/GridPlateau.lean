module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridPlateau.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBox
public import DiamondDimerizationEntropy.GridBand
public import DiamondDimerizationEntropy.GridPad
public import DiamondDimerizationEntropy.FlowAbrupt

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open FlowHall Grid3 Finset
noncomputable section

def block (D : Finset Cell) (l r : Cell) (m : ℕ) := packet (site D) (pad l r m)

private theorem between_of_mem {V E : Type} [DecidableEq V] [Fintype E]
    {f : E → V} {I O : Finset V} {e : E} (hi : f e ∉ I) (ho : f e ∈ O) :
    e ∈ between f I O := mem_filter.mpr ⟨mem_univ _,hi,ho⟩

theorem plateau (σ : Stack) (D : Finset Cell) (l r : Cell) (n : ℕ)
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) {k : ℕ} (hk : 1944 ≤ k) :
    Band (tail σ D) (head σ D) (block D l r (3*(n+2)))
      (between (tail σ D) (block D l r (n+2)) (block D l r (5*(n+2)))) k n := by
  have space : ∀ x ∈ shell (down l (3*(n+2))) (up r (3*(n+2))), cube x (n+2) ⊆ D := by
    intro x hx y hy
    have hp : x ∈ pad l r (3*(n+2)) := (mem_filter.mp hx).1
    exact sub (pad_mono l r (by omega) (pad_near hp hy))
  have hd : pad l r (3*(n+2)) ⊆ D := (pad_mono l r (by omega)).trans sub
  refine Grid3.band _ _ (chart σ D) hd ?_ ?_ ?_ hk space ?_
  · simp only [down,up]; omega
  · simp only [down,up]; omega
  · simp only [down,up]; omega
  intro x hx e he
  have close : e.val.1 ∈ cube x (n+2) := by
    rcases (mem_touch _ _).mp he with ht|hh
    · obtain ⟨y,hy,i,eq⟩ := mem_packet.mp ht
      have hy' := cube_mono x (Nat.le_succ (n+1)) hy
      rw [((site_eq D (space x hx hy') _ _).mp eq).1]
      exact hy'
    · obtain ⟨y,hy,i,eq⟩ := mem_packet.mp hh
      have hy' := cube_mono x (Nat.le_succ (n+1)) hy
      have dest := ((site_eq D (space x hx hy') _ _).mp eq).1
      apply cube_step hy
      rw [← dest]
      exact symm_mem_cube (dst_mem σ _ _)
  apply between_of_mem
  · intro hi
    obtain ⟨y,hy,i,eq⟩ := mem_packet.mp hi
    have yd := sub (pad_mono l r (by omega) hy)
    apply shell_far hx close (show (n+2)+(n+2) < 3*(n+2) by omega)
    rw [((site_eq D yd _ _).mp eq).1]
    exact hy
  · have hp : x ∈ pad l r (3*(n+2)) := (mem_filter.mp hx).1
    exact mem_packet.mpr ⟨e.val.1,pad_mono l r (by omega) (pad_near hp close),false,rfl⟩

end
end DiamondDimerizationEntropy.GridIce
