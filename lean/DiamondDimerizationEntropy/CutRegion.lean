module

public import DiamondDimerizationEntropy.CayleyCut
@[expose] public section
namespace DiamondDimerizationEntropy.CayleyCut
open OpenRouting Rewire ClosedIce Finset Dimer
open scoped Classical
noncomputable section
variable {N : Type} [Fintype N] [DecidableEq N] [AddCommGroup N]
    {r : Routing N} {v : Fin 4 → N} {L M : Type}

/-- A region of whole two-vertex cells, with all crossing wires recorded.
No compatibility between the different unused ports is required. -/
structure Region (r : Routing N) (L : Type) where
  inSet : Set N
  cut : Finset (Slot N)
  get : Full r → L
  data : L → State N
  recover : ∀ a b, (∀ i ∈ inSet, ∀ t, data a (i,t) = data b (i,t)) → a = b
  same : ∀ x, ∀ i ∈ inSet, ∀ t, data (get x) (i,t) = x.val (i,t)
  one : ∀ a, ∀ i ∈ inSet, ∀ t, PairGraph.total (data a (i,t)) = 1
  cross : ∀ p ∉ cut, (p.1 ∈ inSet ↔ (r p).1 ∈ inSet)
  wire : ∀ a, ∀ p ∉ cut, p.1 ∈ inSet → Linked r (data a) p

namespace Region

variable (R : Region r L)

def attach (x : Full r) (a : L) : State N := fun u =>
  if u.1 ∈ R.inSet then R.data a u else x.val u

def insert (x : Full r) (a : L) : Loose r R.cut := by
  refine ⟨R.attach x a,?_,?_⟩
  · rintro ⟨i,t⟩
    by_cases hi : i ∈ R.inSet
    · simpa [attach,hi] using R.one a i hi t
    simpa [attach,hi] using x.property.1 (i,t)
  intro p hp
  have h := mem_compl.mp hp
  by_cases hi : p.1 ∈ R.inSet
  · simpa [Linked,src,dst,mark,attach,hi,(R.cross p h).mp hi] using R.wire a p h hi
  simpa [Linked,src,dst,mark,attach,hi,mt (R.cross p h).mpr hi] using x.property.2 p (mem_univ _)

def swap (z : Full r × L) : Loose r R.cut × L := (R.insert z.1 z.2,R.get z.1)

omit [AddCommGroup N] in
theorem swap_inj : Function.Injective R.swap := by
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  have g : R.get x = R.get y := congrArg Prod.snd eq
  have f (i t) : R.attach x a (i,t) = R.attach y b (i,t) :=
    congrArg (fun z : Loose r R.cut × L => z.1.val (i,t)) eq
  apply Prod.ext
  · apply Subtype.ext
    funext u
    rcases u with ⟨i,t⟩
    change x.val (i,t) = y.val (i,t)
    by_cases hi : i ∈ R.inSet
    · rw [← R.same x i hi t,← R.same y i hi t,g]
    simpa [attach,hi] using f i t
  exact R.recover a b (fun i hi t => by simpa [attach,hi] using f i t)

variable [Fintype L]
theorem dominate (h : Simple r v) {k : ℕ} (bound : R.cut.card ≤ k)
    (f : L → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (Fintype.card L : ℝ) * (∑ x : Full r, f (R.get x)) ≤
    (Fintype.card (Full r) : ℝ) * ((cost k : ℝ) * ∑ a, f a) := by
  have low : (∑ x : Full r × L, f (R.swap x).2) ≤
      ∑ y : Loose r R.cut × L, f y.2 := by
    rw [← sum_image (s:=univ) (f:=fun y : Loose r R.cut × L => f y.2) R.swap_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _
  simp only [Fintype.sum_prod_type,swap,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at low
  refine low.trans ?_
  rw [← mul_assoc,mul_comm (Fintype.card (Full r) : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h.cut R.cut).trans (Nat.mul_le_mul_right _ (cost_mono bound))) (sum_nonneg fun _ _ => hf _)

def together (R : Region r L) (T : Region r M) (h : ∀ i ∈ R.inSet, i ∉ T.inSet) :
    Region r (L × M) where
  inSet := R.inSet ∪ T.inSet
  cut := R.cut ∪ T.cut
  get x := (R.get x,T.get x)
  data a p := if p.1 ∈ R.inSet then R.data a.1 p else T.data a.2 p
  recover a b g := by
    refine Prod.ext (R.recover _ _ ?_) (T.recover _ _ ?_)
    · exact fun i hi t => by simpa [hi] using g i (Or.inl hi) t
    exact fun i hi t => by simpa [show i ∉ R.inSet from fun e => h i e hi] using g i (Or.inr hi) t
  same x i hi t := by
    rcases hi with e|e
    · simpa [e] using R.same x i e t
    simpa [show i ∉ R.inSet from fun u => h i u e] using T.same x i e t
  one a i hi t := by
    rcases hi with e|e
    · simpa [e] using R.one a.1 i e t
    simpa [show i ∉ R.inSet from fun u => h i u e] using T.one a.2 i e t
  cross p hp := by
    simp only [mem_union,not_or] at hp
    exact or_congr (R.cross p hp.1) (T.cross p hp.2)
  wire a p hp hi := by
    simp only [mem_union,not_or] at hp
    rcases hi with e|e
    · simpa [Linked,src,dst,mark,e,(R.cross p hp.1).mp e] using R.wire a.1 p hp.1 e
    have hn : p.1 ∉ R.inSet := fun u => h _ u e
    simpa [Linked,src,dst,mark,hn,mt (R.cross p hp.1).mpr hn] using T.wire a.2 p hp.2 e

end Region

end
end DiamondDimerizationEntropy.CayleyCut
