module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridMixed.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridBoundary

public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

private theorem bound (B : Finset Cell) (A D F G : Finset ℤ)
    (π : Cell × ℤ × ℤ × ℤ × ℤ → Cell × Cell) {n : ℕ}
    (ha : A.card ≤ n) (hd : D.card ≤ n) (hf : F.card ≤ n) (hg : G.card ≤ n) :
    ((B ×ˢ A ×ˢ D ×ˢ F ×ˢ G).image π).card ≤ B.card*n^4 := by
  apply card_image_le.trans
  simp only [card_product]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul ha (Nat.mul_le_mul hd
    (Nat.mul_le_mul hf hg))).trans_eq ?_)
  simp [pow_succ, Nat.mul_assoc]

theorem mixed (X Y Z : Finset ℤ) (S T B : Finset Cell)
    (hS : S ⊆ X ×ˢ Y ×ˢ Z) (hT : T ⊆ X ×ˢ Y ×ˢ Z)
    (hit : ∀ p ∈ S, ∀ q ∈ T, (∃ x, (x,p.2.1,p.2.2) ∈ B) ∨
      (∃ y, (q.1,y,p.2.2) ∈ B) ∨ (∃ z, (q.1,q.2.1,z) ∈ B))
    (n : ℕ) (hx : X.card ≤ n) (hy : Y.card ≤ n) (hz : Z.card ≤ n) :
    S.card*T.card ≤ 3*B.card*n^4 := by
  let first : Cell × ℤ × ℤ × ℤ × ℤ → Cell × Cell :=
    fun ⟨b,x,u,v,w⟩ => ((x,b.2),(u,v,w))
  let middle : Cell × ℤ × ℤ × ℤ × ℤ → Cell × Cell :=
    fun ⟨b,x,y,v,w⟩ => ((x,y,b.2.2),(b.1,v,w))
  let last : Cell × ℤ × ℤ × ℤ × ℤ → Cell × Cell :=
    fun ⟨b,x,y,z,w⟩ => ((x,y,z),(b.1,b.2.1,w))
  let A := (B ×ˢ X ×ˢ X ×ˢ Y ×ˢ Z).image first
  let D := (B ×ˢ X ×ˢ Y ×ˢ Y ×ˢ Z).image middle
  let F := (B ×ˢ X ×ˢ Y ×ˢ Z ×ˢ Z).image last
  have sub : S ×ˢ T ⊆ A ∪ (D ∪ F) := by
    rintro ⟨⟨x,y,z⟩,⟨u,v,w⟩⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have p := hS hs
    have q := hT ht
    simp only [mem_product] at p q
    simp only [mem_union]
    rcases hit _ hs _ ht with ⟨i,hi⟩ | ⟨j,hj⟩ | ⟨k,hk⟩
    · exact Or.inl (mem_image.mpr ⟨((i,y,z),x,u,v,w),by simp [hi,p.1,q],rfl⟩)
    · exact Or.inr (Or.inl (mem_image.mpr ⟨((u,j,z),x,y,v,w),
        by simp [hj,p.1,p.2.1,q.2],rfl⟩))
    · exact Or.inr (Or.inr (mem_image.mpr ⟨((u,v,k),x,y,z,w),
        by simp [hk,p,q.2.2],rfl⟩))
  rw [← card_product, Nat.mul_assoc]
  have h₁ : A.card ≤ B.card*n^4 := bound _ _ _ _ _ first hx hx hy hz
  have h₂ : D.card ≤ B.card*n^4 := bound _ _ _ _ _ middle hx hy hy hz
  have h₃ : F.card ≤ B.card*n^4 := bound _ _ _ _ _ last hx hy hz hz
  exact (card_le_card sub).trans ((card_union_le A (D ∪ F)).trans (by
    have := card_union_le D F
    omega))

end DiamondDimerizationEntropy.Grid3
