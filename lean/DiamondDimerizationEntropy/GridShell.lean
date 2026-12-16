module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridShell.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridCube

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

def shell (l r : Cell) : Finset Cell :=
  (box l r).filter fun x => x.1 = l.1 ∨ x.1 = r.1 ∨ x.2.1 = l.2.1 ∨
    x.2.1 = r.2.1 ∨ x.2.2 = l.2.2 ∨ x.2.2 = r.2.2

private theorem line {l r : Cell} {a : Cell → Prop}
    (step : ∀ d ∈ ({e1,e2,e3} : Finset Cell), ∀ x ∈ shell l r,
      x+d ∈ shell l r → (a x ↔ a (x+d)))
    (d : Cell) (hd : d ∈ ({e1,e2,e3} : Finset Cell)) (f : ℤ → Cell)
    (hf : ∀ t, f t + d = f (t+1)) {s t : ℤ} (st : s ≤ t)
    (inside : ∀ i, s ≤ i → i ≤ t → f i ∈ shell l r) :
    a (f t) ↔ a (f s) := by
  have aux (n : ℕ) (hn : s + n ≤ t) : a (f (s+n)) ↔ a (f s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step d hd _ (inside (s+n) (by omega) (by omega))
        (by rw [hf]; exact inside _ (by omega) (by omega))
      rw [hf] at h
      rw [Nat.cast_succ,← add_assoc]
      exact h.symm.trans (ih (by omega))
  have eq : s + ((t-s).toNat : ℤ) = t := by omega
  simpa only [eq] using aux (t-s).toNat eq.le

theorem shell_connected {l r : Cell} (h₁ : l.1 < r.1) (h₂ : l.2.1 < r.2.1)
    (_h₃ : l.2.2 < r.2.2) (a : Cell → Prop)
    (step : ∀ d ∈ ({e1,e2,e3} : Finset Cell), ∀ x ∈ shell l r,
      x+d ∈ shell l r → (a x ↔ a (x+d))) :
    ∀ x ∈ shell l r, a x ↔ a l := by
  rintro ⟨x,y,z⟩ hp
  simp only [shell,mem_filter,box,mem_product,mem_Icc] at hp
  have X (j : ℤ) (hj : l.2.1 ≤ j ∧ j ≤ r.2.1)
      (bd : j = l.2.1 ∨ j = r.2.1 ∨ z = l.2.2 ∨ z = r.2.2) :
      a (x,j,z) ↔ a (l.1,j,z) := by
    apply line step e1 (by simp) (fun i => (i,j,z)) (by simp [e1]) hp.1.1.1
    intro i hi hi'
    simp only [shell,mem_filter,box,mem_product,mem_Icc]
    exact ⟨⟨⟨hi,hi'.trans hp.1.1.2⟩,hj,hp.1.2.2⟩,.inr (.inr bd)⟩
  have Y (i : ℤ) (bd : i = l.1 ∨ i = r.1) :
      a (i,y,z) ↔ a (i,l.2.1,z) := by
    apply line step e2 (by simp) (fun j => (i,j,z)) (by simp [e2]) hp.1.2.1.1
    intro j hj hj'
    simp only [shell,mem_filter,box,mem_product,mem_Icc]
    omega
  have Z : a (l.1,l.2.1,z) ↔ a l := by
    apply line step e3 (by simp) (fun k => (l.1,l.2.1,k)) (by simp [e3]) hp.1.2.2.1
    intro k hk hk'
    simp only [shell,mem_filter,box,mem_product,mem_Icc]
    exact ⟨⟨⟨le_rfl,h₁.le⟩,⟨le_rfl,h₂.le⟩,hk,hk'.trans hp.1.2.2.2⟩,.inl trivial⟩
  by_cases bd : x = l.1 ∨ x = r.1
  · exact (Y x bd).trans ((X _ ⟨le_rfl,h₂.le⟩ (.inl rfl)).trans Z)
  · exact (X y hp.1.2.1 (by omega)).trans ((Y _ (.inl rfl)).trans Z)

end DiamondDimerizationEntropy.Grid3
