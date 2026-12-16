module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridSplice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridRelease
public import DiamondDimerizationEntropy.FlowScope
public import DiamondDimerizationEntropy.GridPerimeter
public import DiamondDimerizationEntropy.GridDiscrepancy
public import DiamondDimerizationEntropy.GridFinish

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section
variable (σ : Stack) (D : Finset Cell)


def Flat (l r : Cell) (m : ℕ) (δ C B : ℝ) (q : Bond σ D → ℝ) : Prop :=
  ∀ S, δ*((border (tail σ D) (head σ D) S ∩ between (tail σ D) (block D l r 0)
    (block D l r m)).card:ℝ) ≤ C →
  Discrepancy σ D (mask (tail σ D) (head σ D) (block D l r 0) (block D l r m) q) S B

def Width (l r : Cell) (m N : ℕ) : Prop :=
  r.1-l.1+1+2*(m:ℤ) ≤ N ∧ r.2.1-l.2.1+1+2*(m:ℤ) ≤ N ∧ r.2.2-l.2.2+1+2*(m:ℤ) ≤ N

variable {l r : Cell} {n N k : ℕ} {H F G : Wire → ℝ} {c t δ B : ℝ}

theorem splice
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) (hk : 1944 ≤ k)
    (side : Width l r (6*(n+2)) N)
    (p : Targets (tail σ D) (head σ D) (budget D t) (restrictFlow σ D H)
      (restrictFlow σ D F) (restrictFlow σ D G) c δ k)
    (b : 0 ≤ B) (size : 32*B*factor k ≤ δ*((n:ℝ)+2)*((n:ℝ)+1)^2)
    (ff : Flat σ D l r (6*(n+2)) δ (96*N^2*c) B (restrictFlow σ D F - restrictFlow σ D H))
    (fg : Flat σ D l r (6*(n+2)) δ (96*N^2*c) B (restrictFlow σ D G - restrictFlow σ D H)) :
    ∃ Z, Law σ D t Z ∧ (∀ e ∈ edges σ D, 0 ≤ Z e ∧ Z e ≤ c) ∧
      (∀ e : Wire, e.1 ∈ box l r → Z e = F e) ∧
      (∀ e : Wire, e.1 ∉ pad l r (6*(n+2)) → Z e = G e) := by
  have a := annulus σ D l r n h sub hk
  have j := a.join _ _ p
  have m := a.estimate _ _ p (C := 96*N^2*c)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast perimeter σ D sub (N := N) side) p.hc)
    (by
      intro S hs
      have i := inner_bound σ D h sub b (ff S hs)
      have o := outer_bound σ D h sub b (fg S hs)
      rw [err_mask_in _ _ a] at i
      rw [err_mask_out _ _ a] at o
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+2 by positivity)
      have f : 0 ≤ factor k := by unfold factor; positivity
      linarith only [size, mul_le_mul_of_nonneg_right (add_le_add i o) f])
  obtain ⟨Z,hZ⟩ := j.solution _ _ m
  obtain ⟨z,hz,bz,lz,rz,_⟩ := release σ D sub
    (fun e he => ⟨p.left ⟨e,he⟩, p.left' ⟨e,he⟩⟩)
    (fun e he => ⟨p.right ⟨e,he⟩,p.right' ⟨e,he⟩⟩) hZ
  exact ⟨z,hz,bz,lz,rz⟩

theorem splice_integer
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) (hk : 1944 ≤ k)
    (side : Width l r (6*(n+2)) N)
    (p : Targets (tail σ D) (head σ D) (budget D t) (restrictFlow σ D H)
      (restrictFlow σ D F) (restrictFlow σ D G) c δ k)
    (b : 0 ≤ B) (size : 32*B*factor k ≤ δ*((n:ℝ)+2)*((n:ℝ)+1)^2)
    (ff : Flat σ D l r (6*(n+2)) δ (96*N^2*c) B (restrictFlow σ D F - restrictFlow σ D H))
    (fg : Flat σ D l r (6*(n+2)) δ (96*N^2*c) B (restrictFlow σ D G - restrictFlow σ D H))
    (ht : ∃ z : ℤ, t = z) (hc : ∃ z : ℤ, c = z)
    (fi : ∀ e : Wire, e.1 ∈ box l r → ∃ z : ℤ, F e = z)
    (gi : ∀ e ∈ edges σ D, e.1 ∉ pad l r (6*(n+2)) → ∃ z : ℤ, G e = z) :
    ∃ Z, Law σ D t Z ∧ (∀ e ∈ edges σ D, 0 ≤ Z e ∧ Z e ≤ c) ∧
      (∀ e : Wire, e.1 ∈ box l r → Z e = F e) ∧
      (∀ e : Wire, e.1 ∉ pad l r (6*(n+2)) → Z e = G e) ∧
      ∀ e ∈ edges σ D, ∃ z : ℤ, Z e = z := by
  obtain ⟨Y,hy,by',ly,ry⟩ := splice σ D h sub hk side p b size ff fg
  let T := (edges σ D).filter (fun e => e.1 ∈ box l r ∨ e.1 ∉ pad l r (6*(n+2)))
  have ty : ∀ e ∈ T, ∃ z : ℤ, Y e = z := by
    intro e he
    obtain ⟨a,u|v⟩ := mem_filter.mp he
    · rw [ly e u]; exact fi e u
    · rw [ry e v]; exact gi e a v
  obtain ⟨Z,hz,⟨bz,pz⟩,iz,oz⟩ := finish σ D ht hc hy by' (filter_subset _ _) ty
  have fix (e : Wire) (m : e.1 ∈ box l r ∨ e.1 ∉ pad l r (6*(n+2))) : Z e = Y e := by
    by_cases v : e ∈ edges σ D
    · exact pz e (mem_filter.mpr ⟨v,m⟩)
    exact oz e v
  exact ⟨Z,hz,bz,fun e u => (fix e (.inl u)).trans (ly e u),
    fun e v => (fix e (.inr v)).trans (ry e v), iz⟩
end

end DiamondDimerizationEntropy.GridIce
