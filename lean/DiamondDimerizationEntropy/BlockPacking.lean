module

public import DiamondDimerizationEntropy.BlockPartition
public import DiamondDimerizationEntropy.PrismMean
public import DiamondDimerizationEntropy.OpenSubmod
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open ClosedIce

theorem neg_mem (x : Cell) : -x ∈ cube 0 m ↔ x ∈ cube 0 m := by simp [mem_cube]

/-- Complete the interior partial routing to a permutation by reversing the
coordinates on the missing bonds. These added bonds are never wired. -/
def flip (x : Tile m) : Tile m := ⟨-x.val,(neg_mem _).mpr x.property⟩

def linkTo (p : Slot (Tile m)) : Slot (Tile m) :=
  if h : GridIce.dst diamond p.2 p.1.val ∈ cube 0 m then (⟨_,h⟩,p.2) else (flip p.1,p.2)

def linkFrom (p : Slot (Tile m)) : Slot (Tile m) :=
  if h : GridIce.src diamond p.2 p.1.val ∈ cube 0 m then (⟨_,h⟩,p.2) else (flip p.1,p.2)


def wiring (m : ℕ) : Routing (Tile m) where
  toFun := linkTo
  invFun := linkFrom
  left_inv := by
    rintro ⟨x,k⟩
    by_cases h : GridIce.dst diamond k x.val ∈ cube 0 m
    · simp [linkTo,linkFrom,h,x.property]
    have u : GridIce.src diamond k (flip x).val ∉ cube 0 m := by
      rw [show GridIce.src diamond k (flip x).val = -GridIce.dst diamond k x.val by
        simp [GridIce.src,GridIce.dst,diamond,flip,sub_eq_add_neg,add_comm]]
      exact mt (neg_mem _).mp h
    simp [linkTo,linkFrom,h,u,show flip (flip x) = x from Subtype.ext (neg_neg x.val)]
  right_inv := by
    rintro ⟨x,k⟩
    by_cases h : GridIce.src diamond k x.val ∈ cube 0 m
    · simp [linkTo,linkFrom,h,x.property]
    have u : GridIce.dst diamond k (flip x).val ∉ cube 0 m := by
      rw [show GridIce.dst diamond k (flip x).val = -GridIce.src diamond k x.val by
        simp [GridIce.src,GridIce.dst,diamond,flip,sub_eq_add_neg,add_comm]]
      exact mt (neg_mem _).mp h
    simp [linkTo,linkFrom,h,u,show flip (flip x) = x from Subtype.ext (neg_neg x.val)]

def internal (m : ℕ) :=
  univ.filter fun p : Slot (Tile m) => GridIce.dst diamond p.2 p.1.val ∈ cube 0 m

theorem meets (x y : Tile m) (j : Fin 4) (h : GridIce.dst diamond j x.val = y.val) :
    (x,j) ∈ internal m ∧ wiring m (x,j) = (y,j) := by
  have e : GridIce.dst diamond j x.val ∈ cube 0 m := h.symm ▸ y.property
  exact ⟨mem_filter.mpr ⟨mem_univ _,e⟩,by simp [wiring,linkTo,h,y.property]⟩

theorem within {p : Slot (Tile m)} (h : p ∈ internal m) :
    GridIce.dst diamond p.2 p.1.val = (wiring m p).1.val ∧ (wiring m p).2 = p.2 := by
  have z := (mem_filter.mp h).2
  simp [wiring,linkTo,z]

theorem legal_iff_rows (x : State (Tile m)) :
    OpenRouting.Legal (wiring m) (internal m) x ↔
    OpenRouting.Consistent diamond (cube 0 m) x := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i j k e
    obtain ⟨a,b⟩ := meets i j k e
    have p := h (i,k) a
    rw [Linked,b] at p
    exact p
  intro h p hp
  obtain ⟨a,b⟩ := within hp
  simpa only [Linked,mark,OpenRouting.src,OpenRouting.dst,b] using h _ _ _ a

def asRows (m : ℕ) : Block m ≃ Filling (wiring m) (internal m) :=
  (rowEquiv _ _).trans (Equiv.subtypeEquivRight (fun x => (legal_iff_rows x).symm))

namespace Partition
variable (B : Partition m d I)

def pack : Packing d I (wiring m) (internal m) where
  loc := ⟨fun a => ⟨locate B.center a,B.into a.1 _ a.2.property⟩,
    fun _ _ h => B.inj (congrArg Subtype.val h)⟩
  port := Equiv.refl _
  bond i x y k e := by
    apply meets
    change GridIce.dst diamond k (B.center i + x.val) = B.center i + y.val
    rw [← e]
    simp [GridIce.dst,diamond,add_assoc]

instance : B.pack.Covered where
  all p := by
    obtain ⟨i,y,e⟩ := B.onto p.val p.property
    exact ⟨(i,y),Subtype.ext e⟩

def restrict (G : Wire → ℝ) : Fields d I :=
  fun i e => G (offset (B.center i) e.val)

theorem coord (G : Wire → ℝ) (x : Tile m) (s : Bool) (k : Fin 4) :
    B.pack.coord ((x,s),k) (B.restrict G) = G (socket diamond (x.val,s) k) := by
  obtain ⟨i,y,e⟩ := B.onto x.val x.property
  have eq : B.pack.loc (i,y) = x := Subtype.ext e
  rw [← eq]
  change B.pack.coord ((B.pack.loc (i,y),s),B.pack.port k) _ = _
  rw [Packing.coord_in]
  change G (offset (B.center i) (Packing.wire y s k).val) =
    G (socket diamond (B.center i + y.val,s) k)
  rw [← shift_socket]
  cases s <;> rfl

theorem current (G : Wire → ℝ) (p : Port (Tile m)) :
    B.pack.current (B.restrict G) p = G (socket diamond (p.1.1.val,p.1.2) p.2) - 1/4 := by
  change B.pack.coord ((p.1.1,p.1.2),p.2) (B.restrict (fun e => G e - 1/4)) = _
  rw [B.coord]

theorem sealed (G : Wire → ℝ) : B.pack.Sealed (B.restrict G) := by
  intro p hp
  obtain ⟨a,b⟩ := within hp
  simp only [B.current,OpenRouting.src,OpenRouting.dst,socket,ite_true,Bool.false_eq_true,
    ite_false,b,← a,GridIce.src_dst]

end Partition

end
end DiamondDimerizationEntropy.Blocks
