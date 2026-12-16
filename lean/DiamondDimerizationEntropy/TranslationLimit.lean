module

public import DiamondDimerizationEntropy.TranslationShear
public import DiamondDimerizationEntropy.TranslationBox

/-!
Shape independence for every fixed periodic stacking word. Compare two
quotients by way of their diagonal product, then send the test box to
infinity. The injectivity radius is the only geometric parameter used.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 PhysicalBoxes Filter Topology
noncomputable section

variable {G H T : Type} [AddCommGroup G] [AddCommGroup H]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype T] [DecidableEq T] [Nonempty T]
  (P : Pattern T) (φ : Cell →+ G) (ψ : Cell →+ H) {n : ℕ}

def loss (n : ℕ) : ℝ := 2 * Real.log 2 * (124 * (1/(n:ℝ)))

theorem loss_zero : Tendsto loss atTop (𝓝 0) := by
  unfold loss
  simpa only [mul_zero] using
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 124).const_mul (2 * Real.log 2)

theorem relative_boundary {b g n : ℕ} (hn : 0 < n) (hg : 0 < g)
    (h : (2*n+1)^3 * b ≤ g * ((2*(n+2)+1)^3 - (2*n+1)^3)) :
    (b : ℝ) / g ≤ 124 * (1 / (n:ℝ)) := by
  have bound : ((2*(n+2)+1)^3 - (2*n+1)^3) * n ≤ 124 * (2*n+1)^3 := by
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    have l : 0 ≤ 944*n^3 + 1344*n^2 + 620*n + 124 := Nat.zero_le _
    nlinarith only [l]
  have p : b*n ≤ g*124 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2*n+1)^3 by positivity)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right n h).trans
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left g bound).trans_eq ?_
    ring
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (124:ℝ)]
  exact_mod_cast p

theorem product_limit (hn : 0 < n) (h : Embedded φ (n+2)) :
    |rate P (φ.prod ψ) - rate P φ| ≤ loss n := by
  obtain ⟨f,b⟩ := small_bad φ ψ h
  exact (product_rate P φ ψ f).trans <| mul_le_mul_of_nonneg_left
    (relative_boundary hn Fintype.card_pos b) (by positivity)

theorem compare (hn : 0 < n) (h : Embedded φ (n+2)) (i : Embedded ψ (n+2)) :
    |rate P φ - rate P ψ| ≤ loss n + loss n := by
  apply (abs_sub_le _ (rate P (φ.prod ψ)) _).trans
  rw [abs_sub_comm (rate P φ)]
  refine add_le_add (product_limit P φ ψ hn h) ?_
  rw [product_symmetry]
  exact product_limit P ψ φ hn i

theorem bound (hn : 0 < n) (h : Embedded φ (n+2)) :
    |rate P φ - ThermodynamicLimit.entropy P| ≤ loss n + loss n := by
  have lim := (ThermodynamicLimit.valid P).2 id id id tendsto_id tendsto_id tendsto_id
  apply le_of_tendsto ((lim.const_sub (rate P φ)).abs)
  filter_upwards [eventually_gt_atTop (2*(n+2))] with m hm
  let : NeZero m := ⟨by omega⟩
  change |rate P φ - BoxRates.rate P m m m| ≤ _
  rw [← rect_rate]
  exact compare P φ (rect m) hn h (rect_embedded hm)

variable {A : ℕ → Type} [∀ i, AddCommGroup (A i)]

/-- Every fixed finite window eventually embeds without identifications. -/
def Large (u : ∀ i, Cell →+ A i) := ∀ r : ℕ, ∀ᶠ i in atTop, Embedded (u i) r

theorem tendsto [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ∀ i, Cell →+ A i} (h : Large u) :
    Tendsto (fun i => rate P (u i)) atTop (𝓝 (ThermodynamicLimit.entropy P)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have z := loss_zero.add loss_zero
  rw [add_zero] at z
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and (z.eventually_lt_const he)).exists
  filter_upwards [h (n+2)] with i hi
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (bound P (u i) hn hi) hs

theorem graph_limit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ∀ i, Cell →+ A i} (h : Large u) (d : Distinct P) :
    Tendsto (fun i => Real.log (D (graphOf P (u i))) / (Nat.card (Bool × A i × T) : ℝ))
      atTop (𝓝 (ThermodynamicLimit.entropy P)) := by
  apply (tendsto P h).congr'
  filter_upwards [h 1] with i hi
  exact (rate_eq P (u i) d hi).symm

end
end DiamondDimerizationEntropy.Translation
