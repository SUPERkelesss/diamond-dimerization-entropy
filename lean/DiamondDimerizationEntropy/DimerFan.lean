module

public import DiamondDimerizationEntropy.HomogeneousChart
public import DiamondDimerizationEntropy.LogEnvelope
public import DiamondDimerizationEntropy.LogRamp
public import DiamondDimerizationEntropy.LogWalls

/-!
# Compact strict variations for the dimer triangle

The pointwise envelope of two affine planes furnishes a reserve
on any compact angular strip above the frozen lower barrier. This
removes the strict-trial hypothesis from HomogeneousChart.fan.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.DimerFan
open Set MeasureTheory Real LogGeometry LogEnvelope LogRamp LogReserve
open AngularDomination AngularCorner HomogeneousChart SlabIntegral
noncomputable section

variable {h : ℝ → ℝ} {u v m δ : ℝ}

theorem safe_plane {p j : ℝ} (c : ℝ) (hx : δ ≤ p)
    (hp : p+j+2*δ ≤ 1) (hm : p-j+2*δ ≤ 1) :
    Safe δ (plane p j c) := by
  refine ⟨plane_lip _ _ _,_,measurable_const,plane_gradient _ _ _,?_⟩
  intro _ e he
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at he
  obtain ⟨a,b⟩ := max_le_iff.mp he
  change 0 ≤ p+e.1 ∧ p+e.1+(j+e.2) ≤ 1 ∧ p+e.1-(j+e.2) ≤ 1
  rw [abs_le] at a b
  constructor
  · linarith
  · constructor <;> linarith

/-- In physical coordinates the lower plane is c + mx - (1-2m)z. -/
theorem place_first (hm : Monotone h) (ha : -1 < h u) :
    ∃ m c : ℝ, 0 < m ∧ m ≤ 1/8 ∧ 0 < c ∧
      ∀ x, band u v 0 x → plane m (1-2*m) c x < lift h x := by
  let b := 1+h u
  let c := b/4
  let m := min (1/8) (b/(2*(|v|+2)))
  have hb : 0 < b := by unfold b; linarith
  have hm₀ : 0 < m := lt_min (by norm_num) (by positivity)
  have hc : 0 < c := by unfold c; positivity
  have hm₁ : m * (2*(|v|+2)) ≤ b :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨m,c,hm₀,min_le_left _ _,hc,?_⟩
  intro x hx
  have h₁ : 1 ≤ exp x.2 := one_le_exp_iff.mpr hx.2.1
  have h₂ := mul_le_mul_of_nonneg_left (hx.1.2.trans (le_abs_self v)) hm₀.le
  have h₃ : c+(m*x.1-(1-2*m)) < h x.1 := by
    unfold c b
    unfold b at hm₁
    linarith [hm hx.1.1]
  have h₄ := mul_lt_mul_of_pos_left h₃ (exp_pos x.2)
  unfold plane lift
  linarith [mul_le_mul_of_nonneg_right h₁ hc.le]

theorem first_depth (hb : ∀ s, h s ≤ min s 0) (hm : 0 < m) (hu : m ≤ 1/8)
    {c : ℝ} {x : P} (ha : plane m (1-2*m) c x < lift h x) : c ≤ exp x.2 := by
  have h₁ : h x.1 ≤ m*x.1 := by
    rcases le_total 0 x.1 with hx|hx
    · exact (le_min_iff.mp (hb x.1)).2.trans (mul_nonneg hm.le hx)
    · have ht := mul_le_mul_of_nonpos_right (show m ≤ 1 by linarith) hx
      linarith [(le_min_iff.mp (hb x.1)).1]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos x.2).le
  unfold plane lift at ha
  linarith [mul_pos (exp_pos x.2) hm]

theorem second_wall (hb : ∀ s, h s ≤ min s 0) {M : ℝ} {x : P}
    (ha : plane (1/2) (-1/4) (-M) x < lift h x) : LogWalls.wall (1/4) M x ≤ 0 := by
  have h₁ : h x.1 + (1/4)*|x.1| ≤ (1/2)*x.1 := by
    obtain ⟨a,b⟩ := le_min_iff.mp (hb x.1)
    rcases le_total 0 x.1 with hx|hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonpos hx]; linarith
  unfold plane lift at ha
  unfold LogWalls.wall
  linarith [mul_le_mul_of_nonneg_left h₁ (exp_pos x.2).le]

theorem reserve (hl : LipschitzWith 1 h) (hm : Monotone h) (hb : ∀ s, h s ≤ min s 0)
    (hg : ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ triangle)
    (ha : -1 < h u) : Reserve u v h := by
  obtain ⟨m,c,hm₀,hm₁,hc,hs⟩ := place_first (v := v) hm ha
  obtain ⟨M,hM,hwall⟩ := LogWalls.below hl.continuous u v (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨B,hB,hbox⟩ := LogWalls.bounded (show (0:ℝ) < 1/4 by norm_num) hM hc
  let R := max B (max (-u) v)
  have hr : B ≤ R := le_max_left _ _
  have ht : max (-u) v ≤ R := le_max_right _ _
  have hi : Icc u v ⊆ Icc (-R) R := Icc_subset_Icc
    (by linarith [(max_le_iff.mp ht).1]) (max_le_iff.mp ht).2
  let V := fun x => max (plane m (1-2*m) c x) (plane (1/2) (-1/4) (-M) x)
  have safe : Safe (m/2) V := Safe.max
    (safe_plane _ (by linarith) (by linarith) (by linarith))
    (safe_plane _ (by linarith) (by linarith) (by linarith))
  have inside (x) (hx : band u v 0 x) : V x < lift h x := by
    refine max_lt (hs x hx) ?_
    have ha' := hwall x hx.1 ⟨hx.2.1,by linarith [hx.2.2]⟩
    unfold LogWalls.wall at ha'
    unfold plane lift
    linarith [mul_le_mul_of_nonneg_left (le_abs_self x.1) (exp_pos x.2).le,exp_pos x.2]
  have outside (x) (hx : x ∉ box R 0) : lift h x ≤ V x := by
    by_contra! ht'
    obtain ⟨a,b⟩ := max_lt_iff.mp ht'
    obtain ⟨p,q⟩ := hbox x (first_depth hb hm₀ hm₁ a) (second_wall hb b)
    exact hx ⟨⟨by linarith [p.1],by linarith [p.2]⟩,
      ⟨by linarith [q.1],by linarith [q.2]⟩⟩
  have mg : Measurable (flux h) :=
    (measurable_id.mul (measurable_deriv h)).sub hl.continuous.measurable
  refine ⟨R,m/2,comparison (lift_lip hl) (lift_gradient hl)
    (measurable_deriv h) mg (Measure.quasiMeasurePreserving_fst.ae hg)
    safe (by linarith) (hB.trans hr) hi inside outside⟩

/-- No strict trial, angular supports or smoothness of the cost are assumed.
The local minimizing property is expressed on logarithmic coordinates. -/
theorem fan {D : ℝ} {L : P → ℝ} (hD : 0 ≤ D) (cost : Cost L D)
    (hf : StrictOffSides L) (hl : LipschitzWith 1 h) (hm : Monotone h)
    (hb : ∀ s, h s ≤ min s 0) (hleft : ∀ s ≤ -1, h s = s)
    (hg : ∀ᵐ s : ℝ, (deriv h s,flux h s) ∈ triangle) (opt : Solves L h)
    (s : ℝ) : h s = min s (-1) :=
  HomogeneousChart.fan hD cost hf hl hm hb hleft hg opt
    (fun _ _ _ _ ha => reserve hl hm hb hg ha) s

end
end DiamondDimerizationEntropy.DimerFan
