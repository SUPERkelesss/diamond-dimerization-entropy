module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshBand.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSample
public import DiamondDimerizationEntropy.MeshOscillation

/-! The upper field after a horizontal convolution and an average
over a complete vertical band. The only mesh error in identifying this
average with the mean of the charged fields is the test oscillation. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt)
open scoped BigOperators
noncomputable section

theorem expect_bound₂ {ι κ : Type} {s : Finset ι} {t : Finset κ}
    (hs : s.Nonempty) (ht : t.Nonempty)
    {f : ι → κ → ℝ} {C : ℝ} (h : |∑ i ∈ s, ∑ j ∈ t, f i j| ≤ ∑ _i ∈ s, ∑ _j ∈ t, C) :
    |𝔼 i ∈ s, 𝔼 j ∈ t, f i j| ≤ C := by
  simp only [expect_eq_sum_div_card,← sum_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [div_le_iff₀ (by exact_mod_cast hs.card_pos),
    div_le_iff₀ (by exact_mod_cast ht.card_pos)]
  refine h.trans_eq ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  ring

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {K : G → ℝ} {ε : ℝ} {d T R : ℕ}
  {σ : ℕ → Bool} {A : Rows} {V : ℕ → Raw → Tilt}

def groupMarks (d : ℕ) (a : ℕ → G → Tilt) (t : ℕ) (z : G) :=
  𝔼 k ∈ strip d t, a k z

def priced (x y : G) (P d : ℕ) (σ : ℕ → Bool) (K : G → ℝ) (V : ℕ → Raw → Tilt) :=
  groupMarks d (fun k => sample x y P σ K (k+1) (V k))

theorem sample_close (h : Kernel x y ε K) (hr : 0 < R)
    (a : Valid σ (T*width d) (R*width d) A) (avg : Averaged σ T R d A V)
    (t : Fin T) (z : G) (j : Fin 4) :
    |groupMarks d (outgoing x y (R*width d) σ K A) t.val z j -
      priced x y (R*width d) d σ K V t.val z j| ≤ 5*width d*ε := by
  let w := fun k p => K (z - coord x y σ (k+1) p)
  have g : Grad x y ε K := h.lip
  have s := tile_test a avg t j w (fun i u v => (g.reflect z).tile σ i u v 1)
  simp only [priced,groupMarks,outgoing,sample,weighted,expect_apply,
    ← expect_sub_distrib,← mul_sub]
  exact expect_bound₂ (strip_ne d t.val) (square_ne (Nat.mul_pos hr (Nat.succ_pos _))) s

theorem priced_mem (h : Kernel x y ε K) (c : Chart x y (R*width d)) (hr : 0 < R)
    (a : Valid σ (T*width d) (R*width d) A) (avg : Averaged σ T R d A V)
    (t : ℕ) (ht : t < T) (z : G) :
    priced x y (R*width d) d σ K V t z ∈ domain :=
  mean_mem (strip_ne d t) (fun k hk => sample_mem (f := V k) h c
    (Nat.mul_pos hr (Nat.succ_pos _)) _ _ (fun _ m => avg.mem a (strip_lt ht hk) m) _)

theorem priced_le (h : Kernel x y ε K) (c : Chart x y (R*width d)) (hr : 0 < R)
    (a : Valid σ (T*width d) (R*width d) A) (avg : Averaged σ T R d A V)
    (t : ℕ) (ht : t < T) :
    (𝔼 z, charge (priced x y (R*width d) d σ K V t z)) ≤
      𝔼 k ∈ strip d t, 𝔼 p ∈ square (R*width d), charge (V k p) := by
  let F := fun k => sample x y (R*width d) σ K (k+1) (V k)
  have m (k) (hk : k ∈ strip d t) : ∀ p ∈ square (R*width d), V k p ∈ domain :=
    fun _ hp => avg.mem a (strip_lt ht hk) hp
  have p (z) (k) (hk : k ∈ strip d t) : F k z ∈ domain :=
    sample_mem h c (Nat.mul_pos hr (Nat.succ_pos _)) _ _ (m k hk) z
  refine (expect_le_expect fun z _ => jensen (a := fun k => F k z) (strip_ne d t) (p z)).trans ?_
  rw [expect_comm]
  exact expect_le_expect fun k hk => sample_cost h c (Nat.mul_pos hr (Nat.succ_pos _))
    σ (k+1) (m k hk)

end
end DiamondDimerizationEntropy.Mesh
