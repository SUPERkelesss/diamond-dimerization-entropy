module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridBoundary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ProjectionThree
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section
namespace DiamondDimerizationEntropy.Grid3
open Finset

abbrev Cell := ℤ × ℤ × ℤ
def e1 : Cell := (1,0,0)
def e2 : Cell := (0,1,0)
def e3 : Cell := (0,0,1)

def side (S : Finset Cell) (d : Cell) := S.filter (fun x => x+d ∉ S)

private theorem projection_le (S : Finset Cell) (d : Cell) (π : Cell → ℤ × ℤ) (f : Cell → ℤ)
    (same : ∀ x, π (x+d) = π x) (inc : ∀ x, f x < f (x+d)) :
    (S.image π).card ≤ (side S d).card := by
  refine le_trans (card_le_card (t := (side S d).image π) ?_) card_image_le
  intro y hy
  obtain ⟨x,hx,e⟩ := mem_image.mp hy
  obtain ⟨z,hz,hm⟩ := exists_max_image (S.filter (fun x => π x = y)) f
    ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hz
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨hs,fun h => ?_⟩,he⟩
  exact (inc z).not_ge (hm _ (mem_filter.mpr ⟨h,(same z).trans he⟩))

theorem iso (S : Finset Cell) :
    S.card^2 ≤ (side S e1).card * (side S e2).card * (side S e3).card := by
  have h1 := projection_le S e1 Prod.snd Prod.fst
    (by intro x; simp [e1]) (by intro x; simp [e1])
  have h2 := projection_le S e2 (fun x => (x.1,x.2.2)) (fun x => x.2.1)
    (by intro x; simp [e2]) (by intro x; simp [e2])
  have h3 := projection_le S e3 (fun x => (x.1,x.2.1)) (fun x => x.2.2)
    (by intro x; simp [e3]) (by intro x; simp [e3])
  refine (ProjectionThree.loomis S).trans ((Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h1).trans_eq ?_)
  ac_rfl

theorem side_neg (S : Finset Cell) (d : Cell) : (side S (-d)).card = (side S d).card := by
  have eq : (S.filter fun x => x + d ∈ S).card = (S.filter fun x => x + -d ∈ S).card := by
    apply card_bij' (fun x _ => x+d) (fun x _ => x + -d)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨b,by simpa using a⟩
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨b,by simpa using a⟩
    · intro x _; simp
    · intro x _; simp
  unfold side
  have a := card_filter_add_card_filter_not (s := S) (fun x => x + d ∈ S)
  have b := card_filter_add_card_filter_not (s := S) (fun x => x + -d ∈ S)
  omega

end DiamondDimerizationEntropy.Grid3
