module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshPoint.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshDeposit

/-! Pointwise estimates for the inverse lift. The tangential
coordinates need only vary slowly within each horizontal plane. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset
noncomputable section

variable {G : Type} [AddCommGroup G] {x y p : G} {η D : ℝ}

theorem make_near {b j q : G → ℝ} {s : Bool} {b₀ j₀ q₀ : ℝ}
    (b1 : |b p-b₀| ≤ D) (b2 : |b (p+x)-b₀| ≤ D) (j1 : |j p-j₀| ≤ D)
    (w1 : |unlat y s q p - orient s q₀| ≤ D)
    (w2 : |unlat y s q (p+x) - orient s q₀| ≤ D) (i : Fin 4) :
    |make x y s b j q p i - marks s b₀ j₀ q₀ i| ≤ 6*D := by
  have h := (abs_nonneg _).trans b1
  simp only [abs_le] at b1 b2 j1 w1 w2
  rw [make]
  refine (marks_near (δ := 3*D) ?_ ?_ ?_ i).trans_eq (by ring)
  · rw [pair,abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · cases s <;> simp only [orient_true,orient_false,pair,abs_le] at w1 w2 ⊢ <;>
      constructor <;> linarith

theorem unlat_near {q : G → ℝ} (h : Grad x y η q) (s : Bool) (p : G) :
    |unlat y s q p - orient s (q p)| ≤ η ∧
    |unlat y s q (p+x) - orient s (q p)| ≤ 2*η := by
  cases s
  · simp only [unlat,Bool.false_eq_true,ite_false,orient_false,sub_self,abs_zero]
    have e := abs_le.mp (h p x (.inl rfl))
    exact ⟨h.nonneg,abs_le.mpr ⟨by linarith [h.nonneg],by linarith [h.nonneg]⟩⟩
  · simp only [unlat,ite_true,orient_true,two_mul]
    exact ⟨h.back p y (.inr rfl),(abs_sub_le _ (q (p+x)) _).trans
      (add_le_add (h.back _ y (.inr rfl)) (h p x (.inl rfl)))⟩

variable {d T t k : ℕ} {σ : ℕ → Bool} {U : Flow G}

theorem Flow.Smooth.row_grad (h : U.Smooth x y T η) (σ : ℕ → Bool) (ht : t < T) (j : Fin 4) :
    Grad x y (2*η) (fun p => U.row σ t p j) := by
  intro p v hv
  obtain ⟨b,a,q⟩ := h _ ht p v hv
  exact marks_near b a q _

theorem width_aux (d : ℕ) (he : 0 ≤ η) : η ≤ width d*η :=
  le_mul_of_one_le_left he (by exact_mod_cast Nat.succ_pos (2*d))

namespace Sealed
variable (a : Sealed x y (width d) σ T U) (g : U.Smooth x y T η)
include a g

theorem close_pair (ht : t < T) (hk : k ∈ strip d t) (p : G)
    (i : ℕ) (hi : i ≤ 1) :
    |(U.refineFlow x y d T).b (k+i) p - U.b (t+1) p| ≤ 3*width d*η ∧
    |(U.refineFlow x y d T).b (k+i) (p+x) - U.b (t+1) p| ≤ 3*width d*η := by
  have u := (g.grad ht).1.nonneg
  constructor
  · exact (a.close_b g ht hk p i hi).trans (by linarith only [u,width_aux d u])
  refine (abs_sub_le _ (U.b (t+1) (p+x)) _).trans
    ((add_le_add (a.close_b g ht hk (p+x) i hi) ((g.grad ht).1 p x (.inl rfl))).trans ?_)
  linarith only [width_aux d u]

theorem close_outgoing (ht : t < T) (hk : k ∈ strip d t) (p : G) (j : Fin 4) :
    |(U.refineFlow x y d T).rebuild x y (stretch d σ) k p j - U.row σ t p j| ≤
      18*width d*η := by
  have u := (g.grad ht).1.nonneg
  have e := width_aux d u
  have v := U.tangential x y ht hk
  rw [Flow.rebuild,v.1,v.2,stretch,strip_iff.mp hk,Flow.row]
  obtain ⟨b1,b2⟩ := a.close_pair g ht hk p 1 le_rfl
  obtain ⟨w1,w2⟩ := unlat_near (g.grad ht).2.2 (σ t) p
  exact (make_near b1 b2 (by rw [sub_self,abs_zero]; positivity)
    (w1.trans (by linarith)) (w2.trans (by linarith)) j).trans_eq (by ring)

end Sealed
end
end DiamondDimerizationEntropy.Mesh
