module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridSampleLines.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridChart
public import DiamondDimerizationEntropy.GridTwoLines
import Mathlib.Tactic.Ring

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset FlowHall
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem sample_lines (l r : E → V) {w : Cell → Bool → V} {π : V → Cell}
    {o : Cell} {n : ℕ} {A : Finset E}
    (h : Chart l r w π (cube o (n+2)))
    (inside : touch l r (packet w (cube o (n+1))) ⊆ A) (S : Finset V) :
    (S ∩ packet w (cube o (n+1))).card * (Sᶜ ∩ packet w (cube o (n+1))).card ≤
      1944 * (n+1)^4 * (border l r S ∩ A).card := by
  let Q := cube o (n+1)
  let B := defect l r π (border l r S ∩ A)
  let C := fun D : Finset V => Q.filter (fun x => ∃ i, w x i ∈ D)
  have sub : Q ⊆ cube o (n+2) := cube_mono o (Nat.le_succ _)
  have count (D : Finset V) : (D ∩ packet w Q).card ≤ 2*(C D).card := by
    have le : D ∩ packet w Q ⊆ (C D ×ˢ (univ : Finset Bool)).image (Function.uncurry w) := by
      intro v hv
      obtain ⟨hd,hv⟩ := mem_inter.mp hv
      obtain ⟨x,hx,i,rfl⟩ := mem_packet.mp hv
      exact mem_image.mpr ⟨(x,i),mem_product.mpr ⟨mem_filter.mpr ⟨hx,i,hd⟩,mem_univ _⟩,rfl⟩
    refine ((card_le_card le).trans card_image_le).trans_eq ?_
    simp [card_product,Nat.mul_comm]
  have transfer {x : Cell} (hx : x ∈ Q) (bx : x ∉ B) {i : Bool} {v : V}
      (e : linked l r (w x i) v) : w x i ∈ S ↔ v ∈ S := by
    have hw : w x i ∈ packet w Q := mem_packet.mpr ⟨x,hx,i,rfl⟩
    have loc := h.loc x (sub hx) i
    obtain ⟨f,⟨hl,hr⟩|⟨hl,hr⟩⟩ := e
    · have hf := inside (mem_touch l r |>.mpr (Or.inl (hl.symm ▸ hw : l f ∈ packet w Q)))
      by_contra hn
      have he : f ∈ border l r S := (mem_border l r).mpr (by rwa [hl,hr])
      exact bx (mem_union.mpr (.inl (mem_image.mpr ⟨f,mem_inter.mpr ⟨he,hf⟩,by simp [hl,loc]⟩)))
    · have hf := inside (mem_touch l r |>.mpr (Or.inr (hr.symm ▸ hw : r f ∈ packet w Q)))
      by_contra hn
      have he : f ∈ border l r S := (mem_border l r).mpr (by rw [hl,hr]; exact fun e => hn e.symm)
      exact bx (mem_union.mpr (.inr (mem_image.mpr ⟨f,mem_inter.mpr ⟨he,hf⟩,by simp [hr,loc]⟩)))
  have same {x : Cell} (hx : x ∈ Q) (bx : x ∉ B) (i j : Bool) : w x i ∈ S ↔ w x j ∈ S := by
    have e := transfer hx bx (h.withinCell x (sub hx))
    cases i <;> cases j <;> first | rfl | exact e | exact e.symm
  have color {x : Cell} (hx : x ∈ Q) (bx : x ∉ B) (i : Bool) : x ∈ C S ↔ w x i ∈ S := by
    constructor
    · intro hc
      obtain ⟨_,j,hj⟩ := mem_filter.mp hc
      exact (same hx bx j i).mp hj
    · exact fun hi => mem_filter.mpr ⟨hx,i,hi⟩
  have width (u : ℤ) : (Icc (u-↑(n+1 : ℕ)) (u+↑(n+1 : ℕ))).card ≤ 3*(n+1) := by
    rw [Int.card_Icc]
    omega
  have lines : (C S).card * (C Sᶜ).card ≤ 3*B.card*(3*(n+1))^4 := by
    refine two_lines (C S) (C Sᶜ) B (filter_subset _ Q) (filter_subset _ Q) ?_ ?_
      _ (width o.1) (width o.2.1) (width o.2.2)
    · intro x hs ht
      by_contra bx
      obtain ⟨hx,i,hi⟩ := mem_filter.mp ht
      exact (mem_compl.mp hi) ((color hx bx i).mp hs)
    · intro d hd x hx hy bx by'
      obtain ⟨i,j,e⟩ := h.across d hd x (sub hx) (sub hy)
      exact (color hx bx i).trans ((transfer hx bx e).trans (color hy by' j).symm)
  calc
    _ ≤ 2*(C S).card * (2*(C Sᶜ).card) := Nat.mul_le_mul (count S) (count Sᶜ)
    _ = 4*((C S).card*(C Sᶜ).card) := by ring
    _ ≤ 4*(3*(2*(border l r S ∩ A).card)*(3*(n+1))^4) :=
      Nat.mul_le_mul_left _ (lines.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (defect_card l r π _))))
    _ = _ := by ring

end DiamondDimerizationEntropy.Grid3
