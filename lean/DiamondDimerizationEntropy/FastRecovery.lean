module

public import DiamondDimerizationEntropy.FastTraceError

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize ScalarGrid
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open LogGeometry AngularCorner
open DimerCost (F F_continuous)
open PlaneClass (Lip Material Period FiniteCost cell energy)
open SlabIntegral MeasureTheory
open scoped BigOperators
noncomputable section

section finite
variable {N K H k : ℕ} [NeZero N] [NeZero K]
  {f : ℝ → ℝ} {U : P → ℝ} {q : Penalty (ZMod N)} {r B h g ε : ℝ}

theorem unforced (b : |B| ≤ 1/8) : Interior B 0 (1/10) := by
  refine ⟨by linarith,by norm_num,le_rfl,?_⟩
  intro s
  have w : orient s (0:ℝ) = 0 := by cases s <;> simp
  rw [w,DiamondBackground.rho_zero (in_J (b.trans (by norm_num)))]
  norm_num

/-- Seal at zero force on the fixed slab. The change of force only
affects this slab, because the appended part is exactly homogeneous. -/
theorem finite_recovery (a : Candidate f U) (m : Margin K r B) (hg : Interior B g h)
    (hs : CanSealReady N k 0 (energy F (cell 1) U + 2*ε) ε (r/4))
    (l : k ≤ H) (e : k*correction B 0 ≤ ε) (e' : k*correction B g ≤ ε)
    (p : price N (k*N) F (roll K N B (mix r U)) ≤ energy F (cell 1) U+ε)
    (d : q.cost ((realize N (roll K N B (mix r U))).b 0) ≤ ε) :
    ∃ V, Scalar up (H*N) B V ∧ score q V up (H*N) B g ≤ energy F (cell 1) U+6*ε := by
  obtain ⟨v,ready,cost⟩ := realize_trial (N := N) a m (k*N)
  have hb : |B| ≤ 1/8 := m.mean.trans (by linarith [m.high])
  obtain ⟨W,w,t,b,y⟩ := hs (unforced hb) v ready
    (by linarith only [cost,p,(abs_le.mp (adjust v 0)).1,e])
  obtain ⟨X,x,_,bottom,z⟩ := pad w t hg (Nat.mul_le_mul_right N l)
  refine ⟨X,x,?_⟩
  rw [score,z,bottom,b]
  linarith only [y,cost,p,d,e,e',(abs_le.mp (adjust v 0)).1,
    (abs_le.mp (adjust w 0)).2,(abs_le.mp (adjust w g)).1]

end finite

structure Family (N H : ℕ → ℕ) [∀ n, NeZero (N n)] (β G : ℕ → ℝ) : Prop where
  fine : Tendsto N atTop atTop
  many : Tendsto H atTop atTop
  div : Divisible N
  background : Tendsto β atTop (𝓝 0)
  force : Tendsto G atTop (𝓝 0)
  room : ∀ n, ∃ h, Interior (β n) (G n) h

variable {N H : ℕ → ℕ} [∀ n, NeZero (N n)] {β G : ℕ → ℝ}
  {f : ℝ → ℝ} {U W : P → ℝ} {D ε : ℝ}

theorem Family.sub (a : Family N H β G) {j : ℕ → ℕ} [∀ n, NeZero ((N ∘ j) n)] (h : Tendsto j atTop atTop) :
    Family (N ∘ j) (H ∘ j) (β ∘ j) (G ∘ j) :=
  ⟨a.fine.comp h,a.many.comp h,a.div.sub h,a.background.comp h,a.force.comp h,fun _ => a.room _⟩

theorem Family.bound (a : Family N H β G) (n : ℕ) : |β n| ≤ 1/4 := by
  obtain ⟨h,e⟩ := a.room n
  exact e.bound

theorem Family.correction (a : Family N H β G) (k : ℕ) :
    Tendsto (fun n => k*Fast.correction (β n) (G n)) atTop (𝓝 0) := by
  simpa only [mul_zero] using (correction_limit (.of_forall a.bound) a.background
    a.force).const_mul (k:ℝ)

theorem recovery (a : Family N H β G) (u : Candidate f U) (w : PlaneClass.Fixed f W)
    (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ V, Scalar up (H n*N n) (β n) V ∧
      score (force (N n) W hd) V up (H n*N n) (β n) (G n) ≤ energy F (cell 1) U+6*ε := by
  obtain ⟨r,rp,ru,rt⟩ := choose_mix D he
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨rp.le,ru⟩
  obtain ⟨K,nz,ke⟩ := choose_shift rp
  obtain ⟨k,hs⟩ := (reserve_sealing (g := 0) (mem_of_mem_nhds stable_near)
    (energy F (cell 1) U+2*ε) he (show 0 < r/4 by positivity) (by linarith)).exists
  have e : Tendsto (fun n => k*correction (β n) 0) atTop (𝓝 0) := by
    simpa only [mul_zero] using (correction_limit (.of_forall a.bound) a.background
      (tendsto_const_nhds (x := (0:ℝ)))).const_mul (k:ℝ)
  have t : Tendsto (fun n => ScalarGrid.coord (N n) K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp a.fine)
  have l := ((((t.const_mul 4).add_const (2*r)).add a.background.abs).pow 2).const_mul (D/16)
  rw [mul_zero,zero_add,abs_zero,add_zero] at l
  have p := trial_price (K := K) u a.fine a.background
    (fun n => (a.bound n).trans (by norm_num)) hr k
  filter_upwards [a.fine.eventually hs,a.many.eventually (eventually_ge_atTop k),
    e.eventually (ge_mem_nhds he),(a.correction k).eventually (ge_mem_nhds he),p ε he,
    l.eventually (ge_mem_nhds rt),a.background.abs.eventually
      (ge_mem_nhds (show |(0:ℝ)| < r/8 by rw [abs_zero]; positivity))]
    with n s h e₁ e₂ y z b
  obtain ⟨δ,hg⟩ := a.room n
  exact finite_recovery u (K := K) ⟨rp,ru,ke,b⟩ hg s h e₁ e₂ y
    ((trial_penalty u w hr hd).trans z)

end
end DiamondDimerizationEntropy.Fast
