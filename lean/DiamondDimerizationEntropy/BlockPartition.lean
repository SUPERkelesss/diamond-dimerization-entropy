module

public import DiamondDimerizationEntropy.WindowDomination
public import DiamondDimerizationEntropy.SurfaceBracket
public import DiamondDimerizationEntropy.GridPatch
/-! A partition of a large free cube into congruent cubes. The partial
matching data on all boundary stubs are retained in each restriction. -/
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

def locate (c : I → Cell) (p : I × Tile d) := c p.1 + p.2.val

structure Partition (m d : ℕ) (I : Type) where
  center : I → Cell
  inj : Function.Injective (locate (d:=d) center)
  into : ∀ i, ∀ x ∈ cube 0 d, center i + x ∈ cube 0 m
  onto : ∀ x ∈ cube 0 m, ∃ i, ∃ y : Tile d, center i + y.val = x

def offset (v : Cell) (e : Wire) : Wire := (v+e.1,e.2)
theorem shift_socket (v x : Cell) (t : Bool) (k : Fin 4) :
    offset v (socket diamond (x,t) k) = socket diamond (v+x,t) k := by
  cases t
  · rfl
  simp [offset,socket,GridIce.src,diamond,add_sub_assoc]

namespace Partition
variable (B : Partition m d I)

def one (X : Block m) (i : I) : Block d := by
  let Y : Bits := fun e => if e ∈ edges diamond (cube 0 d) then X.val (offset (B.center i) e)
    else false
  refine ⟨Y,?_,by intro e he; simp only [Y,he,ite_false]⟩
  rintro ⟨x,t⟩ hx
  have h := B.into i _ ((mem_nodes _ (x,t)).mp hx)
  have e : PairGraph.row diamond Y (x,t) =
      PairGraph.row diamond X.val (B.center i+x,t) := by
    funext j
    simp only [PairGraph.row,Function.comp_apply,Y,socket_mem _ _ hx j,ite_true,shift_socket]
  rw [e]
  exact X.property.1 _ ((mem_nodes _ _).mpr h)

theorem one_bit (X : Block m) (i : I) (e : Wire) (he : e ∈ edges diamond (cube 0 d)) :
    (B.one X i).val e = X.val (offset (B.center i) e) := by
  simp only [one,he,ite_true]

theorem covered (e : Wire) (he : e ∈ edges diamond (cube 0 m)) :
    ∃ i, ∃ f ∈ edges diamond (cube 0 d), offset (B.center i) f = e := by
  obtain ⟨t,ht⟩ : ∃ t, (endAt diamond t e).1 ∈ cube 0 m := by
    rcases (mem_edges _ _ _).mp he with a|b
    · exact ⟨false,a⟩
    exact ⟨true,b⟩
  obtain ⟨i,y,g⟩ := B.onto _ ht
  refine ⟨i,socket diamond (y.val,t) e.2,
    socket_mem _ _ ((mem_nodes _ _).mpr y.property) _,?_⟩
  rw [shift_socket,show (B.center i + y.val,t) = endAt diamond t e from Prod.ext g rfl,
    socket_end]

theorem one_inj : Function.Injective B.one := by
  intro X Y h
  apply Subtype.ext
  funext e
  by_cases he : e ∈ edges diamond (cube 0 m)
  · obtain ⟨i,f,hf,rfl⟩ := B.covered e he
    rw [← B.one_bit X i f hf,← B.one_bit Y i f hf,h]
  rw [X.property.2 e he,Y.property.2 e he]

variable [Fintype I]

theorem sum_eq (f : Cell → ℝ) :
    ∑ x ∈ cube 0 m, f x = ∑ i : I, ∑ y : Tile d, f (B.center i+y.val) := by
  have h : cube 0 m = univ.image (locate (d:=d) B.center) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,y,rfl⟩ := B.onto x hx
      exact mem_image.mpr ⟨(i,y),mem_univ _,rfl⟩
    intro hx
    obtain ⟨⟨i,y⟩,_,rfl⟩ := mem_image.mp hx
    exact B.into i _ y.property
  rw [h,sum_image B.inj.injOn,Fintype.sum_prod_type]
  rfl

include B in
theorem volume : vol m = Fintype.card I * vol d := by
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,vol] using
    B.sum_eq (fun _ => 1)

end Partition

def expectation {Ω : Type} [Fintype Ω] (X : Ω → Block m) (p : Ω → ℝ) (e : Wire) :=
  ∑ a, p a * flow (X a).val e

theorem mean_flow {Ω : Type} [Fintype Ω] (X : Ω → Block m) (p : Ω → ℝ)
    (nn : ∀ a, 0 ≤ p a) (tot : ∑ a, p a = 1) :
    GridIce.Feasible diamond (cube 0 m) 1 1 (expectation X p) := by
  constructor
  · intro x hx
    constructor <;> unfold expectation <;> rw [sum_comm] <;> refine Eq.trans (sum_congr rfl ?_) tot
    · intro a _
      rw [← mul_sum,((legal_iff _ _ _).mp (X a).property.1 x hx).1,mul_one]
    · intro a _
      rw [← mul_sum,((legal_iff _ _ _).mp (X a).property.1 x hx).2,mul_one]
  intro e
  have h (a) : 0 ≤ flow (X a).val e ∧ flow (X a).val e ≤ 1 := by
    unfold flow; cases (X a).val e <;> simp
  exact ⟨sum_nonneg (fun a _ => mul_nonneg (nn a) (h a).1),
    (sum_le_sum fun a _ => mul_le_of_le_one_right (nn a) (h a).2).trans_eq tot⟩

end
end DiamondDimerizationEntropy.Blocks
