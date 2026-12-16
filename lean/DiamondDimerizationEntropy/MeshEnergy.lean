module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshEnergy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshLower
public import DiamondDimerizationEntropy.DimerCenter
public import DiamondDimerizationEntropy.ThermodynamicLimit

/-! Convexity estimates for scaling and for replacing a mesh current
by one uniformly close to a feasible reference. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt bulkP entropy)
open scoped BigOperators
noncomputable section

variable {G : Type} {σ : ℕ → Bool} {T : ℕ} {U : Flow G} {r M : ℝ}

theorem charge_scale {s : Bool} {b j q : ℝ} (h : marks s b j q ∈ domain)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    cost s ((1-r)*b) ((1-r)*j) ((1-r)*q) ≤ cost s b j q := by
  have c := PairGraph.entropy_mix h (b := marks s 0 0 0)
    (by rw [zero_marks]; exact center_mem) (sub_nonneg.mpr hr') hr (by ring)
  have e := marks_mix s b j q 0 0 0 r
  simp only [mul_zero,add_zero] at e
  rw [← e,zero_marks,PairGraph.entropy_center] at c
  unfold cost charge
  linarith only [c,mul_le_mul_of_nonneg_left (PairGraph.entropy_max h) hr]

variable [Fintype G] [Nonempty G]

def energy (U : Flow G) (σ : ℕ → Bool) (T : ℕ) :=
  ∑ k ∈ range T, 𝔼 p, charge (U.row σ k p)

def gain (U : Flow G) (g : G → ℝ) := 𝔼 p, g p*U.b 0 p

omit [Nonempty G] in
theorem value_eq (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (g : G → ℝ) :
    U.value σ T g = gain U g - energy U σ T := rfl

theorem gain_bound {g : G → ℝ} (hg : ∀ p, |g p| ≤ M) (u : ∀ p, |U.b 0 p| ≤ 1) :
    |gain U g| ≤ M :=
  (abs_expect_le _ _).trans (expect_le univ_nonempty fun p _ => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((u p).trans (by norm_num))).trans (hg p))

theorem gain_scale {g : G → ℝ} (hg : ∀ p, |g p| ≤ M) (u : ∀ p, |U.b 0 p| ≤ 1)
    (hr : 0 ≤ r) :
    gain U g ≤ gain (U.scale (1-r)) g + r*M := by
  have e : gain (U.scale (1-r)) g = (1-r)*gain U g := by
    rw [gain,gain,mul_expect]
    exact expect_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (gain_bound hg u)).2 hr]

omit [Nonempty G] in
theorem Flow.Admits.energy_scale (a : U.Admits σ T) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    energy (U.scale (1-r)) σ T ≤ energy U σ T :=
  sum_le_sum fun k hk => expect_le_expect fun p _ =>
    charge_scale (a k (mem_range.mp hk) p) hr hr'

omit [Nonempty G] in
theorem Flow.Admits.energy_nonneg (a : U.Admits σ T) : 0 ≤ energy U σ T :=
  sum_nonneg fun k hk => expect_nonneg fun p _ => (charge_bounds (a k (mem_range.mp hk) p)).1

omit [Fintype G] [Nonempty G] in
theorem scale_base {b : G → ℝ} (h : ∀ p, |b p| ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (p : G) :
    |(1-r)*b p| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr')]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr)).trans (h p)

theorem recover_energy {v : ℕ → G → Tilt}
    (hv : ∀ k < T, ∀ p, v k p ∈ domain)
    (hr : 0 < r) (hr' : r ≤ 1)
    (near : ∀ k < T, ∀ p i, |U.row σ k p i - v k p i| ≤ r/4) :
    (U.scale (1-r)).Admits σ T ∧
      energy (U.scale (1-r)) σ T ≤ (∑ k ∈ range T, 𝔼 p, charge (v k p)) + T*(r*bulkP 0) := by
  have h (k) (hk : k < T) (p) :=
    recover_marks (s := σ k) (b := U.b (k+1) p) (j := U.j k p) (q := U.q k p)
      (hv k hk p) hr hr' (near k hk p)
  refine ⟨fun k hk p => (h k hk p).1,?_⟩
  have e (k) (hk : k ∈ range T) :
      (𝔼 p, charge ((U.scale (1-r)).row σ k p)) ≤
        (𝔼 p, charge (v k p)) + r*bulkP 0 := by
    rw [← Fintype.expect_const (ι := G) (r*bulkP 0),← expect_add_distrib]
    exact expect_le_expect fun p _ => (h k (mem_range.mp hk) p).2
  simpa only [energy,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] using sum_le_sum e

end
end DiamondDimerizationEntropy.Mesh
