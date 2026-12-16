module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridSampleIso.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridChart
public import DiamondDimerizationEntropy.GridCover

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset FlowHall

variable {V E : Type} [Fintype E] [DecidableEq V]

theorem sample_iso (l r : E → V) {w : Cell → Bool → V} {π : V → Cell} {o : Cell} {n : ℕ}
    (h : Chart l r w π (cube o (n+2))) (S : Finset V)
    (sub : S ⊆ packet w (cube o (n+1))) :
    S.card^2 ≤ (8*(border l r S).card)^3 := by
  let B := defect l r π (border l r S)
  let A := fun i => (cube o (n+2)).filter (fun x => w x i ∈ S)
  have inc : cube o (n+1) ⊆ cube o (n+2) := cube_mono o (by omega)
  have transfer {a b : V} (e : linked l r a b) (ha : π a ∉ B) :
      a ∈ S ↔ b ∈ S := by
    obtain ⟨k,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := e
    · rw [← hl,← hr]
      by_contra hn
      exact ha (mem_union.mpr (Or.inl (mem_image.mpr
        ⟨k,(mem_border l r).mpr hn,congrArg π hl⟩)))
    · rw [← hr,← hl]
      by_contra hn
      exact ha (mem_union.mpr (Or.inr (mem_image.mpr
        ⟨k,(mem_border l r).mpr (fun he => hn he.symm),congrArg π hr⟩)))
  have within (x : Cell) (hx : x ∈ cube o (n+2)) (hb : x ∉ B) (i j : Bool) :
      w x i ∈ S ↔ w x j ∈ S := by
    have e := transfer (h.withinCell x hx) (by rw [h.loc x hx]; exact hb)
    cases i <;> cases j <;> first | exact Iff.rfl | exact e | exact e.symm
  have cover (i : Bool) (d : Cell) (hd : d ∈ ({e1,e2,e3} : Finset Cell))
      (x : Cell) (hx : x ∈ side (A i) d) : x ∈ B ∨ x+d ∈ B := by
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    have inner : x ∈ cube o (n+1) := by
      obtain ⟨y,hy,j,he⟩ := mem_packet.mp (sub hs)
      rw [← h.loc x hx i, he,h.loc y (inc hy)]
      exact hy
    have step : x+d ∈ cube x 1 := by
      simp only [mem_insert,mem_singleton] at hd
      rcases hd with rfl|rfl|rfl <;> norm_num [mem_cube,e1,e2,e3]
    have hy := cube_step inner step
    obtain ⟨j,k,hjk⟩ := h.across d hd x hx hy
    by_contra! no
    have cross := transfer hjk (by rw [h.loc x hx]; exact no.1)
    exact hn (mem_filter.mpr ⟨hy,(within _ hy no.2 k i).mp
      (cross.mp ((within _ hx no.1 i j).mp hs))⟩)
  have bound : S.card ≤ (A false).card + (A true).card := by
    let F := fun i => (A i).image (fun x => w x i)
    have hs : S ⊆ F false ∪ F true := by
      intro v hv
      obtain ⟨x,hx,i,rfl⟩ := mem_packet.mp (sub hv)
      have he : w x i ∈ F i := mem_image.mpr ⟨x,mem_filter.mpr ⟨inc hx,hv⟩,rfl⟩
      cases i
      · exact mem_union_left _ he
      · exact mem_union_right _ he
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
  refine (Nat.pow_le_pow_left bound 2).trans ((two_types _ _ B (cover false) (cover true)).trans
    (Nat.pow_le_pow_left ?_ 3))
  have hb : B.card ≤ 2*(border l r S).card := defect_card l r π _
  omega

end DiamondDimerizationEntropy.Grid3
