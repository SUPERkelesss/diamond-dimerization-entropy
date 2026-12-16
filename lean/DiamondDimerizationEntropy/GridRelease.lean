module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridRelease.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridPlateau
public import DiamondDimerizationEntropy.GridLaw

public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall

theorem release (σ : Stack) (D : Finset Cell) {l r : Cell} {m : ℕ}
    (sub : pad l r m ⊆ D) {F G : Wire → ℝ} {Z : Bond σ D → ℝ} {t c : ℝ}
    (fb : ∀ e ∈ edges σ D, 0 ≤ F e ∧ F e ≤ c)
    (gb : ∀ e ∈ edges σ D, 0 ≤ G e ∧ G e ≤ c)
    (fit : Fits (tail σ D) (head σ D) (budget D t)
      (pin (tail σ D) (block D l r 0) (block D l r m) (restrictFlow σ D F) (restrictFlow σ D G) 0)
      (pin (tail σ D) (block D l r 0) (block D l r m) (restrictFlow σ D F) (restrictFlow σ D G) c) Z) :
    ∃ H, Law σ D t H ∧ (∀ e ∈ edges σ D, 0 ≤ H e ∧ H e ≤ c) ∧
      (∀ e : Wire, e.1 ∈ box l r → H e = F e) ∧
      (∀ e : Wire, e.1 ∉ pad l r m → H e = G e) ∧ (∀ e : Bond σ D, H e.val = Z e) := by
  let H := fun e => if he : e ∈ edges σ D then Z ⟨e,he⟩ else G e
  have eq : restrictFlow σ D H = Z := by
    funext e
    simp only [restrictFlow,H,dite_eq_left e.property]
  have info (e : Bond σ D) := And.intro (fit.1 e) (fit.2.1 e)
  have core (e : Bond σ D) (hi : tail σ D e ∈ block D l r 0) : Z e = F e.val := by
    have z := info e
    simp only [pin,ite_eq_left hi,restrictFlow] at z
    exact le_antisymm z.2 z.1
  have outer (e : Bond σ D) (ho : tail σ D e ∉ block D l r m) : Z e = G e.val := by
    have hi : tail σ D e ∉ block D l r 0 :=
      fun he => ho (packet_mono (pad_mono l r (Nat.zero_le m)) he)
    have z := info e
    simp only [pin,ite_eq_right hi,ite_eq_right ho,restrictFlow] at z
    exact le_antisymm z.2 z.1
  refine ⟨H,(law_iff σ D t H).mpr (by rw [eq]; exact fit.2.2),?_,?_,?_,fun e => congrFun eq e⟩
  · intro e he
    let b : Bond σ D := ⟨e,he⟩
    rw [show H e = Z b from congrFun eq b]
    by_cases hi : tail σ D b ∈ block D l r 0
    · rw [core b hi]
      exact fb e he
    by_cases ho : tail σ D b ∈ block D l r m
    · simpa only [pin,ite_eq_right hi,ite_eq_left ho] using info b
    · rw [outer b ho]
      exact gb e he
  · intro e he
    have hp : e.1 ∈ pad l r 0 := by rwa [pad_zero]
    have edge := (mem_edges σ D e).mpr (.inl (sub (pad_mono l r (Nat.zero_le m) hp)))
    exact (congrFun eq ⟨e,edge⟩).trans (core _ (mem_packet.mpr ⟨e.1,hp,false,rfl⟩))
  · intro e he
    by_cases edge : e ∈ edges σ D
    · refine (congrFun eq ⟨e,edge⟩).trans (outer _ ?_)
      intro ho
      obtain ⟨y,hy,i,ey⟩ := mem_packet.mp ho
      have ex : e.1 = y := ((site_eq D (sub hy) _ _).mp ey).1
      exact he (ex.symm ▸ hy)
    · simp only [H,dite_eq_right edge]

end DiamondDimerizationEntropy.GridIce
