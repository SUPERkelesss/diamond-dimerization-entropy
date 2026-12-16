module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshClose.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshLevels

/-! Consistency of the staggered currents and the charged four-tuples.
The bound is uniform in the number and positions of sign changes
provided the sign is constant on each compressed band. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (Tilt domain)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {ε : ℝ}
  {d H T : ℕ} {σ : ℕ → Bool} {a : ℕ → G → Tilt}

def RegularRows (x y : G) (H : ℕ) (ε : ℝ) (a : ℕ → G → Tilt) :=
  ∀ k < H, ∀ j, Grad x y ε (fun p => a k p j)

namespace RegularRows

theorem smooth (h : RegularRows x y H ε a) (σ : ℕ → Bool) :
    (collect x y σ a).Smooth x y H (2*ε) := by
  intro k hk p v hv
  have e (p) (j) : |a k (p+v) j - a k p j| ≤ ε := h _ hk j p v hv
  have en := (h k hk 0).nonneg
  have g (p) (j) := abs_le.mp (e p j)
  have eq : p+v+x = p+x+v := by abel
  have ey : p+v+y = p+y+v := by abel
  simp only [collect,B,fwd,plus,minus,lat,W,eq,ey,abs_le]
  cases σ k <;> simp <;>
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [en,g p 3,g p 1,g p 2,g (p+x) 1,g (p+x) 2,g (p+y) 0,g p 0]

theorem row (h : RegularRows x y H ε a) (ha : Stack x y σ H a)
    {k} (hk : k < H) (p : G) (j : Fin 4) :
    |(collect x y σ a).row σ k p j - a k p j| ≤ 2*ε := by
  have n := (h k hk 0).nonneg
  have fx : |fwd x (σ k) (a k) p - J (σ k) (a k p)| ≤ ε := by
    have u := abs_le.mp (h k hk 1 p x (.inl rfl))
    have v := abs_le.mp (h k hk 2 p x (.inl rfl))
    cases σ k <;> simp [fwd,plus,minus,J,abs_le] <;> constructor <;> linarith
  have fy : |lat y (σ k) (a k) p - Q (σ k) (a k p)| ≤ ε := by
    have u := abs_le.mp (h k hk 0 p y (.inr rfl))
    cases σ k <;> simp [lat,Q,W,abs_le] <;> first | exact n | (constructor <;> linarith)
  have t := marks_near (s := σ k) (b := B (a k p)) (b' := B (a k p)) (by simpa using n)
    fx fy j
  rw [reconstruct _ (ha.ok k hk p).2] at t
  exact t

theorem compress (h : RegularRows x y (T*width d) ε a) (ha : Stack x y σ (T*width d) a)
    (reg : Regular σ d) {t : ℕ} (ht : t < T) (z : G) (j : Fin 4) :
    |((collect x y σ a).compress d).row (bands d σ) t z j - groupMarks d a t z j| ≤
      10*width d*ε := by
  let U := collect x y σ a
  let b := fun k => U.b (k+1) z
  let u := fun k => U.j k z
  let v := fun k => U.q k z
  let M := marks (bands d σ t) (𝔼 k ∈ strip d t, b k) (𝔼 k ∈ strip d t, u k)
    (𝔼 k ∈ strip d t, v k)
  have en := (h _ (strip_lt ht (show t*width d ∈ strip d t by
    rw [strip_iff,Nat.mul_div_cancel _ (Nat.succ_pos _)])) 0).nonneg
  let δ := (width d:ℝ)*(2*(2*ε))
  have de : 0 ≤ δ := by unfold δ; positivity
  have e : |(U.compress d).b (t+1) z - 𝔼 k ∈ strip d t, b k| ≤ δ := by
    rw [abs_sub_comm]
    exact abs_mean_const (strip_ne d t) fun k hk => (h.smooth σ).variation ha.div ht hk z
  have p : |(U.compress d).row (bands d σ) t z j - M j| ≤ 2*δ :=
    marks_near (s := bands d σ t) e
      (show |(𝔼 k ∈ strip d t, u k) - 𝔼 k ∈ strip d t, u k| ≤ δ by simpa using de)
      (show |(𝔼 k ∈ strip d t, v k) - 𝔼 k ∈ strip d t, v k| ≤ δ by simpa using de) j
  have q : |M j - groupMarks d a t z j| ≤ 2*ε := by
    unfold M groupMarks
    rw [marks_avg (strip_ne d t),expect_apply,expect_apply]
    apply abs_mean (strip_ne d t)
    intro k hk
    rw [bands,← strip_sign reg hk]
    exact h.row ha (strip_lt ht hk) z j
  refine (abs_sub_le _ (M j) _).trans ((add_le_add p q).trans ?_)
  have sw : (1:ℝ) ≤ width d := by exact_mod_cast Nat.succ_pos (2*d)
  unfold δ
  linarith only [mul_le_mul_of_nonneg_right sw en]

end RegularRows
end
end DiamondDimerizationEntropy.Mesh
