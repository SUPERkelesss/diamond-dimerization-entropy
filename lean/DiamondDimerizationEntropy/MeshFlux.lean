module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshFlux.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismCut

/-! Centered currents on a rectangular mesh. The coordinates use an
integer shear of one signed lattice step per layer. In these coordinates
the physical transverse current q is σ (r + b/3), with r measured
in positive-layer coordinates. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (Tilt domain entropy bulkP)
open scoped BigOperators
noncomputable section

def orient {E : Type*} [Neg E] (s : Bool) (x : E) : E := if s then x else -x

@[simp] theorem orient_true {E : Type*} [Neg E] (x : E) : orient true x = x := rfl
@[simp] theorem orient_false {E : Type*} [Neg E] (x : E) : orient false x = -x := rfl

@[simp] theorem orient_twice {E : Type*} [InvolutiveNeg E] (s : Bool) (x : E) :
    orient s (orient s x) = x := by cases s <;> simp

def marks (s : Bool) (b j q : ℝ) : Tilt :=
  ![1/4 - orient s q, 1/4 + (orient s q-b+orient s j)/2,
    1/4 + (orient s q-b-orient s j)/2, 1/4 + b]

def cost (s : Bool) (b j q : ℝ) := charge (marks s b j q)

theorem marks_sum (s : Bool) (b j q : ℝ) : ∑ i, marks s b j q i = 1 := by
  rw [Fin.sum_univ_four]; simp [marks]; ring

theorem marks_mem {s : Bool} {b j q : ℝ} :
    marks s b j q ∈ domain ↔
    -(1:ℝ)/4 ≤ b ∧ orient s q ≤ 1/4 ∧ |j| ≤ 1/2 + orient s q - b := by
  have a : |orient s j| = |j| := by cases s <;> simp
  rw [← a,abs_le]
  constructor
  · intro h
    have h0 := h.1 0
    have h1 := h.1 1
    have h2 := h.1 2
    have h3 := h.1 3
    simp [marks] at h0 h1 h2 h3
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  rintro ⟨p,t,g,u⟩
  refine ⟨fun i => ?_,marks_sum _ _ _ _⟩
  fin_cases i <;> simp [marks] <;> constructor <;> linarith

theorem marks_bounds {s : Bool} {b j q : ℝ} (h : marks s b j q ∈ domain) :
    |b| ≤ 1 ∧ |j| ≤ 1 ∧ |q| ≤ 1 := by
  obtain ⟨p,t,g⟩ := marks_mem.mp h
  have a : |orient s q| = |q| := by cases s <;> simp
  rw [← a]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [abs_nonneg j]

theorem marks_near {s : Bool} {b j q b' j' q' δ : ℝ}
    (hb : |b-b'| ≤ δ) (hj : |j-j'| ≤ δ) (hq : |q-q'| ≤ δ) (i : Fin 4) :
    |marks s b j q i - marks s b' j' q' i| ≤ 2*δ := by
  have := abs_nonneg (b-b')
  rw [abs_le] at hb hj hq ⊢
  cases s <;> fin_cases i <;> simp [marks] <;> constructor <;> linarith

theorem marks_scale (s : Bool) (b j q r : ℝ) (i : Fin 4) :
    marks s (r*b) (r*j) (r*q) i = 1/4 + r*(marks s b j q i-1/4) := by
  cases s <;> fin_cases i <;> simp [marks] <;> ring

theorem marks_mix (s : Bool) (b j q b' j' q' r : ℝ) :
    marks s ((1-r)*b+r*b') ((1-r)*j+r*j') ((1-r)*q+r*q') =
      PairGraph.mix (1-r) r (marks s b j q) (marks s b' j' q') := by
  funext i
  cases s <;> fin_cases i <;> simp [marks,PairGraph.mix] <;> ring

theorem marks_avg {ι : Type} {D : Finset ι} (ne : D.Nonempty) (s : Bool) (b j q : ι → ℝ) :
    marks s (𝔼 i ∈ D, b i) (𝔼 i ∈ D, j i) (𝔼 i ∈ D, q i) =
      𝔼 i ∈ D, marks s (b i) (j i) (q i) := by
  funext k
  cases s <;> fin_cases k <;> simp [marks,← expect_div,expect_sub_distrib,
    expect_add_distrib,expect_const ne,expect_neg_distrib]

@[simp] theorem zero_marks (s : Bool) : marks s 0 0 0 = fun _ => 1/4 := by
  funext i; cases s <;> fin_cases i <;> simp [marks]

@[simp] theorem cost_zero (s : Bool) : cost s 0 0 0 = 0 := by
  rw [cost,zero_marks,charge,PairGraph.entropy_center,sub_self]

theorem swap_marks (b j q : ℝ) :
    marks false b j q = marks true b j (-q) ∘ Equiv.swap 1 2 := by
  funext i; fin_cases i <;> simp [marks,Equiv.swap_apply_def]
  ring

theorem cost_neg {b j q : ℝ} (ha : marks true b j q ∈ domain) :
    cost false b j (-q) = cost true b j q := by
  rw [cost,cost,swap_marks,neg_neg,charge,charge,PairGraph.swap_entropy _ _ ha]

structure Flow (G : Type) where
  b : ℕ → G → ℝ
  j : ℕ → G → ℝ
  q : ℕ → G → ℝ

variable {G : Type} [AddCommGroup G]

def diff (x : G) (f : G → ℝ) (p : G) := f p - f (p-x)

namespace Flow

def row (U : Flow G) (σ : ℕ → Bool) (k : ℕ) (p : G) :=
  marks (σ k) (U.b (k+1) p) (U.j k p) (U.q k p)

def Div (U : Flow G) (x y : G) (c : ℝ) (H : ℕ) :=
  ∀ k < H, ∀ p, U.b k p = U.b (k+1) p + c*(diff x (U.j k) p + diff y (U.q k) p)

def Admits (U : Flow G) (σ : ℕ → Bool) (H : ℕ) :=
  ∀ k < H, ∀ p, U.row σ k p ∈ domain

def Margin (U : Flow G) (σ : ℕ → Bool) (H : ℕ) (δ : ℝ) :=
  ∀ k < H, ∀ p i, |U.row σ k p i - 1/2| ≤ 1/2-δ

def Smooth (U : Flow G) (x y : G) (H : ℕ) (η : ℝ) :=
  ∀ k < H, ∀ p v, v = x ∨ v = y →
    |U.b (k+1) (p+v) - U.b (k+1) p| ≤ η ∧
    |U.j k (p+v) - U.j k p| ≤ η ∧ |U.q k (p+v) - U.q k p| ≤ η

def value [Fintype G] (U : Flow G) (σ : ℕ → Bool) (H : ℕ) (g : G → ℝ) :=
  (𝔼 p, g p * U.b 0 p) - ∑ k ∈ range H, 𝔼 p, charge (U.row σ k p)

end Flow
end
end DiamondDimerizationEntropy.Mesh
