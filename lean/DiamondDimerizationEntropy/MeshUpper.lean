module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshUpper.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshReward

/-! Upper surface bound with a free top on a discrete rectangular
mesh. The tangential tests and the normal traces are actual conserved
currents. All estimates are uniform over the raw exterior. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G}
  {P T R d : ℕ} {σ : ℕ → Bool} {A : Rows} {V : ℕ → Raw → Tilt}
  {ε δ r L : ℝ}

structure Free (x y : G) (c : ℝ) (σ : ℕ → Bool) (T : ℕ) (U : Flow G) : Prop where
  div : U.Div x y c T
  ok : U.Admits σ T
  base : ∀ p, |U.b 0 p| ≤ 1

structure Sealed (x y : G) (c : ℝ) (σ : ℕ → Bool) (T : ℕ) (U : Flow G) : Prop
    extends Free x y c σ T U where
  top : ∀ p, U.b T p = 0

variable [Fintype G] {K g : G → ℝ}

private theorem upper_local (a : Torus σ (T*width d) (R*width d) A)
    (avg : Averaged σ T R d A V) (reg : Regular σ d)
    (c : Chart x y (R*width d)) (hr : 0 < R) (h : Kernel x y ε K)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 15*width d*ε ≤ r/4)
    (t : Fin T) (p : G) :
    let U := ((collect x y σ (outgoing x y (R*width d) σ K A)).compress d).scale (1-r)
    U.row (bands d σ) t.val p ∈ domain ∧
      charge (U.row (bands d σ) t.val p) ≤
        charge (priced x y (R*width d) d σ K V t.val p) + r*bulkP 0 := by
  have hp := Nat.mul_pos hr (Nat.succ_pos (2*d))
  have e : RegularRows x y (T*width d) ε (outgoing x y (R*width d) σ K A) :=
    fun k _ j => sample_grad (f := fun p => A k p false) h hp σ (k+1) (fun p _ => a.ok k p false) j
  dsimp only
  refine recover_marks (b := ((collect x y σ (outgoing x y (R*width d) σ K A)).compress d).b
    (t.val+1) p) (s := bands d σ t.val) (priced_mem h c hr (a.valid _) avg t.val t.isLt p)
    rr rr' ?_
  intro j
  have t₁ := e.compress (sampled a c hp h) reg t.isLt p j
  have t₂ := sample_close h hr (a.valid _) avg t p j
  refine (abs_sub_le _ _ _).trans ((add_le_add t₁ t₂).trans ?_)
  linarith only [small]

theorem upper (a : Torus σ (T*width d) (R*width d) A)
    (avg : Averaged σ T R d A V) (reg : Regular σ d)
    (c : Chart x y (R*width d)) (hr : 0 < R) (ht : 0 < T) (h : Kernel x y ε K)
    (hg : Approx K g δ) (bg : ∀ p, |g p| ≤ L)
    (rr : 0 < r) (rr' : r ≤ 1) (small : 15*width d*ε ≤ r/4) :
    ∃ U : Flow G, Free x y (width d) (bands d σ) T U ∧ U.Smooth x y T (2*ε) ∧
      pairing x y (R*width d) g A - amount d T (R*width d) (penalty V) ≤
        U.value (bands d σ) T g + r*(L+T*bulkP 0) + δ := by
  let F := outgoing x y (R*width d) σ K A
  let U := ((collect x y σ F).compress d).scale (1-r)
  have hp : 0 < R*width d := Nat.mul_pos hr (Nat.succ_pos _)
  have hh : 0 < T*width d := Nat.mul_pos ht (Nat.succ_pos _)
  have localCost := upper_local a avg reg c hr h rr rr' small
  have grad : RegularRows x y (T*width d) ε F :=
    fun k _ j => sample_grad (f := fun p => A k p false) h hp σ (k+1) (fun p _ => a.ok k p false) j
  have le : |1-r| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨U,⟨(sampled a c hp h).div.compress.scale (1-r),
    fun t ht p => (localCost ⟨t,ht⟩ p).1,?_⟩,(grad.smooth σ).compress.scale le,?_⟩
  · intro p
    have t := sample_mem (f := fun q => A 0 q true) h c hp σ 0 (fun q _ => a.ok 0 q true) p
    simp only [U,Flow.scale,Flow.compress,zero_mul]
    change |(1-r)*down x y (σ 0) (F 0) p| ≤ 1
    unfold F
    rw [incoming_down a c hp h hh,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) le).trans (by have h := t.1 3; rw [B,abs_le]; unfold incoming; constructor <;> linarith)
  have m : (∑ t ∈ range T, 𝔼 p, charge (U.row (bands d σ) t p)) ≤
      amount d T (R*width d) (penalty V) + T*(r*bulkP 0) := by
    have e (t) (v : t ∈ range T) :
        (𝔼 p, charge (U.row (bands d σ) t p)) ≤
          (𝔼 k ∈ strip d t, 𝔼 p ∈ square (R*width d), charge (V k p)) + r*bulkP 0 := by
      have lo := expect_le_expect (s := univ) fun p _ =>
        (localCost ⟨t,mem_range.mp v⟩ p).2
      rw [expect_add_distrib,Fintype.expect_const] at lo
      exact lo.trans (add_le_add_left (priced_le h c hr (a.valid _) avg t (mem_range.mp v)) _)
    simpa only [amount,penalty,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] using sum_le_sum e
  have p : pairing x y (R*width d) g A ≤ (𝔼 z, g z * U.b 0 z) + r*L + δ :=
    scaled_pair a c hp hh h hg bg rr.le d
  rw [Flow.value]
  linarith only [m,p]

end
end DiamondDimerizationEntropy.Mesh
