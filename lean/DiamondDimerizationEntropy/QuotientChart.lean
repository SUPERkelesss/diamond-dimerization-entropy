module

public import DiamondDimerizationEntropy.GridCube
public import DiamondDimerizationEntropy.Rewire

/-!
Local coordinates on a finite translation quotient. A map minimizing
the number of defective sites can be overwritten on any embedded cube.
Only the two adjacent layers of its boundary can become defective.
Averaging over all translates gives a bound independent of the shape
and diameter of the quotient.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 Finset
open scoped Classical
noncomputable section

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
  (φ : Cell →+ G) (ψ : Cell →+ H) {n : ℕ}

/-- No identifications within the cube of radius n in the period lattice. -/
def Embedded (φ : Cell →+ G) (n : ℕ) := Set.InjOn φ (cube 0 n : Set Cell)

theorem Embedded.mono {φ : Cell →+ G} {m n : ℕ} (h : Embedded φ n) (e : m ≤ n) :
    Embedded φ m := Set.InjOn.mono (cube_mono _ e) h

def tile (x : G) (n : ℕ) : Finset G := (cube 0 n).image (fun z => x + φ z)

theorem tile_mono (x : G) : Monotone (tile φ x) :=
  fun _ _ a => image_mono _ (cube_mono _ a)

theorem tile_inj (h : Embedded φ n) (x : G) :
    Set.InjOn (fun z => x + φ z) (cube 0 n : Set Cell) :=
  fun _ a _ b e => h a b (add_left_cancel e)

theorem tile_card (h : Embedded φ n) (x : G) :
    (tile φ x n).card = (2*n+1)^3 :=
  (card_image_of_injOn (tile_inj φ h x)).trans (card_cube _ _)

theorem overwrite (h : Embedded φ n) (x : G) (f : G → H) :
    ∃ g : G → H, (∀ z ∈ cube 0 n, g (x + φ z) = ψ z) ∧
      ∀ y ∉ tile φ x n, g y = f y := by
  let u : ↥(cube 0 n) → G := fun z => x + φ z
  have hi : Function.Injective u :=
    fun a b e => Subtype.ext (tile_inj φ h x a.property b.property e)
  let v : ↥(cube 0 n) → H := fun z => ψ z
  refine ⟨Function.extend u v f,fun z hz => hi.extend_apply v f ⟨z,hz⟩,?_⟩
  intro y hy
  apply Function.extend_apply'
  rintro ⟨z,e⟩
  exact hy (mem_image.mpr ⟨z,z.property,e⟩)

def Fits (f : G → H) (x : G) : Prop :=
  ∀ z ∈ cube 0 1, f (x + φ z) = f x + ψ z

theorem step_in {u v : Cell} (hu : u ∈ cube 0 n) (hv : v ∈ cube 0 1) :
    u+v ∈ cube 0 (n+1) ∧ u-v ∈ cube 0 (n+1) := by
  simp only [mem_cube,abs_le,Prod.fst_zero,Prod.snd_zero,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub] at hu hv ⊢
  omega

variable [Fintype G]

def bad (f : G → H) : Finset G := univ.filter fun x => ¬ Fits φ ψ f x

@[simp] theorem mem_bad (f : G → H) (x : G) : x ∈ bad φ ψ f ↔ ¬ Fits φ ψ f x := by
  simp [bad]

theorem improvement (h : Embedded φ (n+2)) (x : G) (f : G → H) :
    ∃ g : G → H, bad φ ψ g ⊆ (bad φ ψ f \ tile φ x n) ∪
      (tile φ x (n+2) \ tile φ x n) := by
  obtain ⟨g,a,b⟩ := overwrite φ ψ (h.mono (Nat.le_succ _)) x f
  refine ⟨g,?_⟩
  intro y hy
  have fail := (mem_bad φ ψ g y).mp hy
  have out : y ∉ tile φ x n := by
    intro m
    obtain ⟨u,hu,rfl⟩ := mem_image.mp m
    apply fail
    intro v hv
    rw [add_assoc,← map_add,a _ (step_in hu hv).1,a _ (cube_mono 0 (Nat.le_succ _) hu),
      map_add]
  by_cases e : y ∈ tile φ x (n+2)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨e,out⟩)
  have outside (d : Cell) (hd : d ∈ cube 0 1) : y + φ d ∉ tile φ x (n+1) := by
    intro m
    obtain ⟨u,hu,r⟩ := mem_image.mp m
    apply e
    refine mem_image.mpr ⟨u-d,(step_in hu hd).2,?_⟩
    rw [map_sub,← add_sub_assoc,r,add_sub_cancel_right]
  refine mem_union_left _ (mem_sdiff.mpr ⟨(mem_bad φ ψ f y).mpr ?_,out⟩)
  intro fit
  apply fail
  intro d hd
  rw [b _ (outside d hd),b _ (fun hy => e (tile_mono φ x (Nat.le_succ _) hy))]
  exact fit d hd

theorem coverage (h : Embedded φ n) (B : Finset G) :
    ∑ x, (B ∩ tile φ x n).card = (2*n+1)^3 * B.card := by
  have one (x : G) :
      (B ∩ tile φ x n).card = ∑ z ∈ cube 0 n, if x + φ z ∈ B then 1 else 0 := by
    rw [← sum_image (f := fun y => if y ∈ B then (1:ℕ) else 0) (tile_inj φ h x),
      sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext y
    simp [tile,and_comm]
  simp_rw [one]
  rw [sum_comm]
  have eq (z : Cell) : (∑ x : G, if x + φ z ∈ B then 1 else 0) = B.card := by
    refine (Equiv.sum_comp (Equiv.addRight (φ z)) (fun y => if y ∈ B then (1:ℕ) else 0)).trans ?_
    simp
  simp_rw [eq]
  rw [sum_const,card_cube,smul_eq_mul]

theorem small_bad [Fintype H] (h : Embedded φ (n+2)) :
    ∃ f : G → H, (2*n+1)^3 * (bad φ ψ f).card ≤
      Fintype.card G * ((2*(n+2)+1)^3 - (2*n+1)^3) := by
  obtain ⟨f,_,m⟩ := exists_min_image univ (fun f => (bad φ ψ f).card) univ_nonempty
  refine ⟨f,?_⟩
  have i := h.mono (show n ≤ n+2 by omega)
  rw [← coverage φ i]
  have bound (x : G) : (bad φ ψ f ∩ tile φ x n).card ≤ (2*(n+2)+1)^3 - (2*n+1)^3 := by
    obtain ⟨g,u⟩ := improvement φ ψ h x f
    have v := (m g (mem_univ _)).trans ((card_le_card u).trans (card_union_le _ _))
    rw [card_sdiff_of_subset (tile_mono φ x (show n ≤ n+2 by omega)),
      tile_card φ h,tile_card φ i] at v
    have e := card_sdiff_add_card_inter (bad φ ψ f) (tile φ x n)
    omega
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum
    (s := (univ : Finset G)) (fun x _ => bound x)

end
end DiamondDimerizationEntropy.Translation
