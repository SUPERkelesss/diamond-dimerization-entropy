module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshLevels.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshBand

/-! Coarsening the vertical mesh by summing its divergence equation.
No vertical regularity is assumed for the two tangential currents. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (Tilt domain)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {ε : ℝ}
  {d H T : ℕ} {σ : ℕ → Bool}

theorem tel_nat (f : ℕ → ℝ) {a b : ℕ} (e : a ≤ b) :
    ∑ k ∈ Ico a b, (f k - f (k+1)) = f a - f b := by
  have h (n : ℕ) : ∑ k ∈ range n, (f k - f (k+1)) = f 0 - f n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]; ring
  have t := sum_range_add_sum_Ico (fun k => f k - f (k+1)) e
  rw [h,h] at t
  linarith only [t]

theorem abs_mean {ι : Type} {s : Finset ι} (ne : s.Nonempty)
    {f g : ι → ℝ} {C : ℝ} (h : ∀ i ∈ s, |f i-g i| ≤ C) :
    |(𝔼 i ∈ s, f i) - 𝔼 i ∈ s, g i| ≤ C := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le ne h)

theorem abs_mean_const {ι : Type} {s : Finset ι} (ne : s.Nonempty)
    {f : ι → ℝ} {g C : ℝ} (h : ∀ i ∈ s, |f i-g| ≤ C) :
    |(𝔼 i ∈ s, f i) - g| ≤ C := by
  simpa only [expect_const ne] using abs_mean ne (g := fun _ => g) h

def bands (d : ℕ) (σ : ℕ → Bool) (t : ℕ) := σ (t*width d)

def stretch (d : ℕ) (σ : ℕ → Bool) (k : ℕ) := σ (k / width d)

theorem stretch_reg (d : ℕ) (σ : ℕ → Bool) : Regular (stretch d σ) d := by
  intro t k h k'
  simp only [stretch,strip_iff.mp (mem_Ico.mpr ⟨h,k'⟩ : k ∈ strip d t),
    Nat.mul_div_cancel _ (show 0 < width d from Nat.succ_pos _)]

@[simp] theorem bands_stretch (d : ℕ) (σ : ℕ → Bool) : bands d (stretch d σ) = σ := by
  funext t
  rw [bands,stretch,Nat.mul_div_cancel _ (Nat.succ_pos _)]

namespace Flow
variable {U : Flow G}

def compress (d : ℕ) (U : Flow G) : Flow G where
  b t := U.b (t*width d)
  j t z := 𝔼 k ∈ strip d t, U.j k z
  q t z := 𝔼 k ∈ strip d t, U.q k z

theorem Div.compress (h : U.Div x y 1 (T*width d)) :
    (U.compress d).Div x y (width d) T := by
  intro t ht z
  have e : ∑ k ∈ strip d t, (U.b k z - U.b (k+1) z) =
      ∑ k ∈ strip d t, (diff x (U.j k) z + diff y (U.q k) z) := by
    refine sum_congr rfl fun k hk => ?_
    rw [h _ (strip_lt ht hk),one_mul,add_sub_cancel_left]
  rw [strip,tel_nat _ (Nat.mul_le_mul_right _ (Nat.le_succ t))] at e
  change U.b (t*width d) z = U.b ((t+1)*width d) z + _
  rw [add_comm,← sub_eq_iff_eq_add]
  rw [← strip] at e
  refine e.trans ?_
  simp only [Flow.compress,diff,← expect_sub_distrib,← expect_add_distrib]
  simpa only [strip_card,diff] using (card_mul_expect (strip d t)
    (fun k => diff x (U.j k) z + diff y (U.q k) z)).symm

theorem Smooth.grad (h : U.Smooth x y H ε) {k : ℕ} (hk : k < H) :
    Grad x y ε (U.b (k+1)) ∧ Grad x y ε (U.j k) ∧ Grad x y ε (U.q k) :=
  ⟨fun p v e => (h _ hk p v e).1,fun p v e => (h _ hk p v e).2.1,
    fun p v e => (h _ hk p v e).2.2⟩

theorem Smooth.compress (h : U.Smooth x y (T*width d) ε) :
    (U.compress d).Smooth x y T ε := by
  intro t ht p v hv
  have le := Nat.mul_le_mul_right (width d) ht
  have h₁ : 0 < (t+1)*width d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine ⟨?_,abs_mean (strip_ne d t) (fun k hk => (h _ (strip_lt ht hk) p v hv).2.1),
    abs_mean (strip_ne d t) (fun k hk => (h _ (strip_lt ht hk) p v hv).2.2)⟩
  simpa only [Flow.compress,Nat.sub_add_cancel h₁] using
    (h ((t+1)*width d-1) ((Nat.sub_lt h₁ Nat.one_pos).trans_le le) p v hv).1

theorem Smooth.step (h : U.Smooth x y H ε) (div : U.Div x y 1 H)
    {k} (hk : k < H) (p : G) : |U.b k p - U.b (k+1) p| ≤ 2*ε := by
  rw [div _ hk,add_sub_cancel_left,one_mul,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [diff,abs_sub_comm]
    exact (h.grad hk).2.1.back p x (.inl rfl)
  rw [diff,abs_sub_comm]
  exact (h.grad hk).2.2.back p y (.inr rfl)

theorem Smooth.variation (h : U.Smooth x y (T*width d) ε) (div : U.Div x y 1 (T*width d))
    {t k} (ht : t < T) (hk : k ∈ strip d t) (p : G) :
    |U.b (k+1) p - (U.compress d).b (t+1) p| ≤ width d*(2*ε) := by
  let n := (t+1)*width d
  have e : k+1 ≤ n := (mem_Ico.mp hk).2
  change |U.b (k+1) p - U.b n p| ≤ _
  rw [← tel_nat (fun i => U.b i p) e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2*ε) fun i hi =>
    h.step div ((mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right _ ht)) p).trans ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have hε := (h.grad (strip_lt ht hk)).1.nonneg
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have l := (mem_Ico.mp hk).1
  exact_mod_cast (show n-(k+1) ≤ width d by unfold n; rw [Nat.succ_mul]; omega)

end Flow
end
end DiamondDimerizationEntropy.Mesh
