module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshRefine.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshUpper

/-! Interpolate the normal current inside a band and hold the two
tangential components constant there. Above the finite test height the
normal component stays constant. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {ε : ℝ} {σ : ℕ → Bool}
  {d T t k : ℕ} {U : Flow G}

theorem strip_start (d t : ℕ) : t*width d ∈ strip d t :=
  strip_iff.mpr (Nat.mul_div_cancel _ (Nat.succ_pos _))

theorem strip_end {d k t : ℕ} (h : k ∈ strip d t) :
    k+1 ∈ strip d t ∨ k+1 = (t+1)*width d := by
  rw [strip,mem_Ico] at h
  rw [strip,mem_Ico]
  omega

namespace Flow

def outflow (x y : G) (U : Flow G) (t : ℕ) (p : G) :=
  diff x (U.j t) p + diff y (U.q t) p

def insideBand (x y : G) (d : ℕ) (U : Flow G) (t k : ℕ) (p : G) :=
  U.b (t+1) p + ((↑((t+1)*width d) : ℝ)-k)*U.outflow x y t p

def refineFlow (x y : G) (d T : ℕ) (U : Flow G) : Flow G where
  b k p := if k < T*width d then U.insideBand x y d (k/width d) k p else U.b T p
  j k p := if k < T*width d then U.j (k/width d) p else 0
  q k p := if k < T*width d then U.q (k/width d) p else 0

theorem tangential (U : Flow G) (x y : G) (ht : t < T) (hk : k ∈ strip d t) :
    (U.refineFlow x y d T).j k = U.j t ∧ (U.refineFlow x y d T).q k = U.q t := by
  simp [refineFlow,strip_lt ht hk,strip_iff.mp hk]

theorem Smooth.outflow_bound (h : U.Smooth x y T ε) (ht : t < T) (p : G) :
    |U.outflow x y t p| ≤ 2*ε := by
  rw [outflow,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [diff,abs_sub_comm]
    exact (h.grad ht).2.1.back p x (.inl rfl)
  rw [diff,abs_sub_comm]
  exact (h.grad ht).2.2.back p y (.inr rfl)

end Flow

namespace Free
variable (h : Free x y (width d) σ T U)
include h

theorem trace (ht : t ≤ T) (p : G) :
    (U.refineFlow x y d T).b (t*width d) p = U.b t p := by
  rcases ht.eq_or_lt with rfl|l
  · simp [Flow.refineFlow]
  have q := strip_lt l (strip_start d t)
  simp only [Flow.refineFlow,ite_eq_left q,strip_iff.mp (strip_start d t),Flow.insideBand,
    Flow.outflow,Nat.succ_mul,Nat.cast_add,add_sub_cancel_left,h.div t l p]

theorem upper_edge (ht : t < T) (hk : k ∈ strip d t) (p : G) :
    (U.refineFlow x y d T).b (k+1) p = U.insideBand x y d t (k+1) p := by
  rcases strip_end hk with e|e
  · simp only [Flow.refineFlow,ite_eq_left (strip_lt ht e),strip_iff.mp e]
  rw [e,h.trace ht,Flow.insideBand,sub_self,zero_mul,add_zero]

theorem fine_div : (U.refineFlow x y d T).Div x y 1 (T*width d) := by
  intro k hk p
  have ht : k / width d < T := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hk
  have a := U.tangential x y ht (strip_of k d)
  rw [h.upper_edge ht (strip_of k d),a.1,a.2,one_mul]
  simp only [Flow.refineFlow,ite_eq_left hk,Flow.insideBand,Flow.outflow,Nat.cast_add,
    Nat.cast_one]
  ring

theorem close_b (s : U.Smooth x y T ε) (ht : t < T) (hk : k ∈ strip d t) (p : G) (i : ℕ)
    (hi : i ≤ 1) :
    |(U.refineFlow x y d T).b (k+i) p - U.b (t+1) p| ≤ width d*(2*ε) := by
  have e : (U.refineFlow x y d T).b (k+i) p = U.insideBand x y d t (k+i) p := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
    · simp only [Nat.add_zero,Flow.refineFlow,ite_eq_left (strip_lt ht hk),strip_iff.mp hk]
    exact h.upper_edge ht hk p
  have b := mem_Ico.mp hk
  rw [e,Flow.insideBand,add_sub_cancel_left,abs_mul]
  have l : |(↑((t+1)*width d) : ℝ)-↑(k+i)| ≤ width d := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (show k+i ≤ (t+1)*width d by omega)))]
    rw [sub_le_iff_le_add]
    exact_mod_cast (show (t+1)*width d ≤ width d + (k+i) by rw [Nat.succ_mul]; omega)
  exact mul_le_mul l (s.outflow_bound ht p) (abs_nonneg _) (by positivity)

end Free
end
end DiamondDimerizationEntropy.Mesh
