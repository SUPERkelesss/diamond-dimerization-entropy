module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairRigidity.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairThreshold

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Ultrafilter ι} {N : ι → ℕ} {f g : ι → Tilt} {h a b : Tilt}

def Concentrates (U : Filter ι) (N : ι → ℕ) (f : ι → Tilt) (a : Tilt) :=
  ∀ u : ℝ, 0 < u → ∀ᶠ m in atTop, ∀ᶠ i in U, trial (cube 0 (N i)) (f i) m a ≤ u

def NearField (U : Filter ι) (f : ι → Tilt) (h : Tilt) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, ∀ j, |f i j-h j| ≤ ε

theorem trimmed {u : ℝ} (hu : 0 < u) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((cube 0 n).card:ℝ) - (cube 0 (n-M)).card ≤ u*(cube 0 n).card := by
  filter_upwards [(small_collar M).eventually (lt_mem_nhds (show 1-u < 1 by linarith))] with n hn
  have dn : 0 < ((cube 0 n).card:ℝ) := by rw [card_cube]; positivity
  change 1-u < ((cube 0 (n-M)).card:ℝ)/(cube 0 n).card at hn
  linarith only [(lt_div_iff₀ dn).mp hn]

theorem vanishing_signal (grow : Tendsto N (U : Filter ι) atTop)
    (nf : NearField U f h) (ng : NearField U g h)
    (c : Concentrates U N f a) (d : Concentrates U N g b)
    (ha : ∑ i, midpoint a b i = 1) {δ : ℝ} (hd : 0 < δ)
    (margin : ∀ i, δ ≤ 2*midpoint a b i ∧ 2*midpoint a b i + δ ≤ 2)
    {u : ℝ} (hu : 0 < u) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in (U : Filter ι),
      signalSum (cube 0 (N i)) (f i) (g i) n ≤ 10*u*(cube 0 (N i)).card := by
  let D := fun i => cube 0 (N i)
  obtain ⟨k,hk,wide,aspect⟩ := choose_aspect hd hu
  have kp : 0 < k := by omega
  have rp := rate_pos k hd
  have cp : 0 < costCoeff k δ := by unfold costCoeff; positivity
  obtain ⟨m₀,hm⟩ := ready ha margin hd hk wide
  have up : 0 < u/(2*costCoeff k δ) := by positivity
  obtain ⟨m,gm,cm,dm⟩ := ((eventually_ge_atTop m₀).and ((c _ up).and (d _ up))).exists
  obtain ⟨M,gm'⟩ := hm m gm
  obtain ⟨L,s⟩ := rare_seen U (fun i => seenRate (D i) (f i) (g i))
    (fun i => seenRate_range _ _ _) (fun i => seenRate_mono _ _ _) hu
  obtain ⟨j,R,jm,jp,hr,w,le,B,hB⟩ := aspect L M
  have pp := penalty_pos h R hu
  obtain ⟨n,nb,drop⟩ := rare_drop U (fun i => powerRate (D i) (f i) (g i))
    (fun i => powerRate_range _ _ _) (fun i => powerRate_mono _ _ _)
    (show 0 < (u/penalty h R u)^2 by positivity) B
  obtain ⟨few,hn,small⟩ := hB n nb
  have ep := expense_pos h R m n
  have eq : 0 < u / expense h R m n := by positivity
  refine ⟨n,hn,?_⟩
  filter_upwards [cm,dm,s (2*n),drop,nf _ eq,ng _ eq,
    grow.eventually (trimmed hu (2*R)),grow.eventually (eventually_ge_atTop (2*R))]
    with i ca cb sa da fa ga trim hi
  have ne : (D i).Nonempty := card_pos.mp (by unfold D; rw [card_cube]; positivity)
  exact threshold (D i) (cube 0 (N i-2*R)) (gm' j jm) hd jp hr w hn le
    (cube_inside _ _ hi) fa ga hu small trim (by rw [mul_div_cancel₀ _ ep.ne']) few sa da
    (small_noise ne cp ca cb)

theorem drift_le (grow : Tendsto N (U : Filter ι) atTop)
    (nf : NearField U f h) (ng : NearField U g h)
    (c : Concentrates U N f a) (d : Concentrates U N g b)
    (fa : Tendsto (fun i => target (cube 0 (N i)) (f i) 3) (U : Filter ι) (𝓝 (a 3)))
    (gb : Tendsto (fun i => target (cube 0 (N i)) (g i) 3) (U : Filter ι) (𝓝 (b 3)))
    (ha : ∑ i, midpoint a b i = 1) {δ : ℝ} (hd : 0 < δ)
    (margin : ∀ i, δ ≤ 2*midpoint a b i ∧ 2*midpoint a b i + δ ≤ 2) :
    a 3 ≤ b 3 := by
  by_contra! bad
  let p := (a 3-b 3)/8
  have hp : 0 < p := by unfold p; linarith
  let u := p^2/2
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n,hn,small⟩ := vanishing_signal grow nf ng c d ha hd margin hu
  have tail : Tendsto (fun i => ((2+16*(n:ℝ))*p+1) *
      (excess (N i)/(cube 0 (N i)).card)) (U : Filter ι) (𝓝 0) := by
    simpa only [mul_zero,excess,Function.comp_apply] using (excess_limit.comp grow).const_mul ((2+16*(n:ℝ))*p+1)
  have goal : 2*p*(a 3 - b 3) ≤ 11*u + 8*p^2 := by
    apply le_of_tendsto ((fa.sub gb).const_mul (2*p))
    filter_upwards [small,tail.eventually (gt_mem_nhds hu)] with i hi ti
    exact drift_threshold _ _ hn _ _ hp.le hi (le_of_lt ti)
  have v : a 3 - b 3 = 8*p := by unfold p; ring
  rw [v] at goal
  unfold u at goal
  nlinarith only [goal,sq_pos_of_pos hp]
end

end DiamondDimerizationEntropy.PairGraph
