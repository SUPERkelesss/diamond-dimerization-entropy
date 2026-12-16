module

public import DiamondDimerizationEntropy.LocalPrism

/-!
Only three pieces of geometry enter the finite test. A slab is
determined by its tiles, its bottom is determined tile by tile,
and replacing a tile at a fixed outer wall preserves the exit.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.FiniteLaw
open Finset Real
noncomputable section

structure Tiling {A X L Y E : Type} (u v : A → X) (W : Window L Y E) (I : Type) where
  read : I → A → L
  unique : ∀ a b, (∀ i, read i a = read i b) → a = b
  aligned : ∀ a b, u a = u b ↔ ∀ i, W.mask (read i a) = W.mask (read i b)
  replace : ∀ i a l, W.wall l = W.wall (read i a) →
    ∃ b, read i b = l ∧ v b = v a ∧ ∀ j, j ≠ i → read j b = read j a

namespace Tiling
variable {A X L Y E I : Type} {u v : A → X} {W : Window L Y E}
  (R : Tiling u v W I)

def see (i : I) (z : A × A) := (R.read i z.1,R.read i z.2)

def EqualAway (i : I) (z z' : A × A) :=
  u z.1 = u z.2 ∧ u z'.1 = u z'.2 ∧ v z.1 = v z'.1 ∧ v z.2 = v z'.2 ∧ ∀ j, j ≠ i → R.see j z = R.see j z'

theorem unique_pair (z z' : A × A) (eq : ∀ j, R.see j z = R.see j z') : z = z' :=
  Prod.ext (R.unique _ _ fun j => congrArg Prod.fst (eq j))
    (R.unique _ _ fun j => congrArg Prod.snd (eq j))

variable [Fintype L] [DecidableEq E] [DecidableEq Y]

theorem repaint {i : I} {e : E} {z : A × A} {q : L × L} (a : u z.1 = u z.2)
    (b : R.see i z ∈ W.joint e) (c : q ∈ W.joint e) :
    ∃ z', u z'.1 = u z'.2 ∧ R.see i z' = q ∧ R.EqualAway i z' z := by
  obtain ⟨s,t⟩ := mem_product.mp (mem_filter.mp b).1
  obtain ⟨m,n⟩ := mem_product.mp (mem_filter.mp c).1
  obtain ⟨x,hx,vx,rx⟩ := R.replace i z.1 q.1 ((mem_filter.mp m).2.trans (mem_filter.mp s).2.symm)
  obtain ⟨y,hy,vy,ry⟩ := R.replace i z.2 q.2 ((mem_filter.mp n).2.trans (mem_filter.mp t).2.symm)
  suffices he : u x = u y from
    ⟨(x,y),he,Prod.ext hx hy,he,a,vx,vy,fun j h => Prod.ext (rx j h) (ry j h)⟩
  apply (R.aligned x y).mpr
  intro j
  by_cases eq : j = i
  · rw [eq,hx,hy]; exact (mem_filter.mp c).2
  rw [rx _ eq,ry _ eq]
  exact (R.aligned _ _).mp a j

variable [Fintype A] [DecidableEq X] [DecidableEq L]

def fiber (i : I) (p : L × L) :=
  (univ : Finset (A × A)).filter fun z => u z.1 = u z.2 ∧ R.see i z = p

def Preserves (i : I) (w : A × A → ℝ) :=
  ∀ z z', R.EqualAway i z z' → w z = w z'

theorem eq_weight {i : I} {w : A × A → ℝ} (h : R.Preserves i w)
    {e : E} {p q : L × L} (hp : p ∈ W.joint e) (hq : q ∈ W.joint e) :
    ∑ z ∈ R.fiber i p, w z = ∑ z ∈ R.fiber i q, w z := by
  classical
  have take {z} (hz : z ∈ R.fiber i p) : ∃ z' ∈ R.fiber i q, R.EqualAway i z' z := by
    obtain ⟨a,b⟩ := (mem_filter.mp hz).2
    obtain ⟨z',t,r,l⟩ := R.repaint a (b.symm ▸ hp) hq
    exact ⟨z',mem_filter.mpr ⟨mem_univ _,t,r⟩,l⟩
  choose f hf ha using fun z hz => take (z := z) hz
  refine sum_bij f hf ?_ ?_ (fun z hz => (h _ _ (ha z hz)).symm)
  · intro x hx y hy eq
    apply R.unique_pair
    intro j
    by_cases e : j = i
    · rw [e,(mem_filter.mp hx).2.2,(mem_filter.mp hy).2.2]
    rw [← (ha x hx).2.2.2.2 j e,← (ha y hy).2.2.2.2 j e,eq]
  intro y hy
  obtain ⟨a,b⟩ := (mem_filter.mp hy).2
  obtain ⟨x,t,r,l⟩ := R.repaint a (b.symm ▸ hq) hp
  have hx : x ∈ R.fiber i p := mem_filter.mpr ⟨mem_univ _,t,r⟩
  refine ⟨x,hx,R.unique_pair _ _ ?_⟩
  intro j
  by_cases eq : j = i
  · rw [eq,(mem_filter.mp (hf x hx)).2.2,b]
  rw [(ha x hx).2.2.2.2 j eq,l.2.2.2.2 j eq]

omit [DecidableEq E] [DecidableEq Y] in
theorem expand (i : I) {w : A × A → ℝ} (zero : ∀ z, u z.1 ≠ u z.2 → w z = 0)
    (g : L × L → ℝ) :
    ∑ z, w z * g (R.see i z) =
      ∑ p, (∑ z ∈ R.fiber i p, w z) * g p := by
  simp only [fiber,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := (univ : Finset (L × L)))]
  apply sum_congr rfl
  intro z _
  by_cases h : u z.1 = u z.2
  · simp [h]
  simp [h,zero z h]

end Tiling
end
end DiamondDimerizationEntropy.FiniteLaw
