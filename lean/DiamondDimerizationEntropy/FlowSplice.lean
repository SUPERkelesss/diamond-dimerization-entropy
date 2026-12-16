module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowSplice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowDensity
public import DiamondDimerizationEntropy.FlowEstimate
public import DiamondDimerizationEntropy.FlowSplit
public import DiamondDimerizationEntropy.FlowBlend
public import DiamondDimerizationEntropy.FlowRound

/-! Quantitative splicing. The two reference flows carry the same divergence.
The coarse comparison bounds the cut size. A second comparison is only
tested on indicators with small boundary. No compactness of BV is used. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

def Separates (D S : Finset V) :=
  ¬ ∃ a : Prop, ∀ e, ¬ (l e ∈ D ↔ r e ∈ D) → (r e ∈ S ↔ a)

def Band (D : Finset V) (A : Finset E) (k n : ℕ) :=
  ∀ S, Separates l r D S → ∃ Q, Sample l r Q A k n ∧
    (S ∩ Q 0).Nonempty ∧ (Sᶜ ∩ Q 0).Nonempty

def residual (b : V → ℝ) (z : E → ℝ) (S : Finset V) :=
  ∑ v ∈ S, (div l r z v - b v)

def factor (k : ℕ) : ℝ := ↑(loss k^2 * k)

variable {D : Finset V} {A W : Finset E} {k n : ℕ} {b : V → ℝ}
  {lo hi h f g x y : E → ℝ} {δ C : ℝ}

structure Join (b : V → ℝ) (lo hi h f g : E → ℝ) (D : Finset V)
    (A : Finset E) (δ : ℝ) (k n : ℕ) : Prop where
  nonempty : lo ≤ hi
  first : div l r f = b
  last : div l r g = b
  refFlow : div l r h = b
  inner : ∀ e, l e ∈ D → lo e ≤ f e ∧ f e ≤ hi e
  outer : ∀ e, l e ∉ D → lo e ≤ g e ∧ g e ≤ hi e
  thick : ∀ e ∈ A, margin lo hi h δ k e
  pos : 0 < δ
  scale : 1 ≤ k
  geo : Band l r D A k n

structure Estimate (b : V → ℝ) (lo hi x y : E → ℝ) (W A : Finset E)
    (δ C : ℝ) (k n : ℕ) : Prop where
  low : lo ≤ x
  high : x ≤ hi
  coarse : ∀ e ∈ W, lo e + δ ≤ x e ∧ x e + δ ≤ hi e
  crude : ∀ S, -residual l r b x S ≤ C
  low' : lo ≤ y
  high' : y ≤ hi
  middle : ∀ e ∈ A, lo e + δ ≤ y e ∧ y e + δ ≤ hi e
  flat : ∀ S, δ * ((border l r S ∩ W).card:ℝ) ≤ C →
    -residual l r b y S * factor k ≤ δ*((n:ℝ)+1)^2

theorem Join.cuts (j : Join l r b lo hi h f g D A δ k n)
    (s : Estimate l r b lo hi x y W A δ C k n) :
    ∀ S, 0 ≤ test l r b lo hi S := by
  obtain ⟨S,_,hs⟩ := exists_min_image (univ : Finset (Finset V)) (test l r b lo hi) univ_nonempty
  have m : Minimum l r b lo hi S := fun T => hs T (mem_univ _)
  suffices 0 ≤ test l r b lo hi S from fun T => this.trans (m T)
  by_contra! bad
  have sep : Separates l r D S :=
    fun phase => bad.not_ge (split_test l r j.first j.last D S j.inner j.outer phase)
  obtain ⟨Q,u,i,o⟩ := j.geo S sep
  have lower := u.border_lower l r j.scale j.refFlow j.pos j.thick m i o
  have lo : ((n:ℝ)+1)^2 ≤ factor k * (border l r S ∩ A).card := by
    unfold factor
    exact_mod_cast lower
  have a := (test_margin l r W S s.low s.high s.coarse).trans_lt bad
  have c := s.crude S
  unfold residual at c
  have bnd := s.flat S (by linarith only [a,c])
  have t := (test_margin l r A S s.low' s.high' s.middle).trans_lt bad
  have kp : 0 < factor k := by
    unfold factor loss
    have : 0 < k := j.scale
    positivity
  unfold residual at bnd
  linarith only [mul_lt_mul_of_pos_right t kp,bnd,mul_le_mul_of_nonneg_left lo j.pos.le]

theorem Join.solution (j : Join l r b lo hi h f g D A δ k n)
    (s : Estimate l r b lo hi x y W A δ C k n) :
    ∃ z, Fits l r b lo hi z :=
  (feasible l r j.nonempty (j.first ▸ total_div_zero l r f)).mpr (j.cuts l r s)

theorem Join.integral (j : Join l r b lo hi h f g D A δ k n)
    (s : Estimate l r b lo hi x y W A δ C k n)
    (bi : ∀ v, ∃ z : ℤ, b v = z) (li : ∀ e, ∃ z : ℤ, lo e = z)
    (ui : ∀ e, ∃ z : ℤ, hi e = z) :
    ∃ z, Fits l r b lo hi z ∧ ∀ e, ∃ i : ℤ, z e = i :=
  integral_feasible l r b lo hi j.nonempty (j.first ▸ total_div_zero l r f)
    bi li ui (j.cuts l r s)

end

end DiamondDimerizationEntropy.FlowHall
