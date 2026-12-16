module

public import DiamondDimerizationEntropy.LiftBounds

/-! Finite-depth estimates for the three intervals of the modified bottom. -/
@[expose] public section
namespace DiamondDimerizationEntropy.StripFlux
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner
noncomputable section

variable {A : Pt → ℝ} {U : Pt → Pt} {H : Pt → ℝ} {a b t ρ : ℝ}

theorem affine (L : Lift A) (h : Field H U) (hab : a ≤ b) (ht : 0 ≤ t)
    (α β γ : ℝ) (hm : ∀ u ∈ triangle, α*u.1 + β*u.2 + γ ≤ flow A u) :
    α*areaSum (normal U) a b t + β*areaSum (slope U) a b t + (b-a)*t*γ ≤
      areaSum (current A U) a b t := by
  have i₁ : Integrable (fun v => α*normal U v) (μ.restrict (rect a b t)) :=
    (h.ip (a := a) (b := b) (t := t)).integrable.const_mul _
  have i₂ : Integrable (fun v => β*slope U v) (μ.restrict (rect a b t)) :=
    (h.ij (a := a) (b := b) (t := t)).integrable.const_mul _
  have i : Integrable (fun v => α*normal U v + β*slope U v) (μ.restrict (rect a b t)) := i₁.add i₂
  rw [← rect_const hab ht γ]
  unfold areaSum
  rw [← integral_const_mul,← integral_const_mul,← integral_add i₁ i₂,
    ← integral_add i (const_int γ)]
  exact integral_mono (i.add (const_int _)) (h.iq L) (fun v => hm _ (h.mem v))

theorem left (L : Lift A) (h : Field H U) (hab : a ≤ b) (ht : 0 ≤ t)
    (he : H (b,0)-H (a,0) = b-a) :
    (b-a)*t/4 - 2*t^2 ≤ areaSum (current A U) a b t := by
  have lo := (h.error hab ht).1
  rw [he] at lo
  have le := affine L h hab ht 1 0 (-3/4) (by
    intro u hu
    unfold flow
    linarith [L.cap _ hu,abs_nonneg u.2])
  linarith

theorem middle (L : Lift A) (h : Field H U) (hab : a ≤ b) (ht : 0 ≤ t)
    (he : H (b,0)-H (a,0) = (b-a)/2)
    (hd : ∀ x ∈ Icc a b, 5/12*t ≤ H (x,0)-H (x,t)) :
    (b-a)*t/6 - 2*t^2 ≤ areaSum (current A U) a b t := by
  have lo := (h.error hab ht).1
  rw [he] at lo
  have le := affine L h hab ht 1 1 (-3/4) (by
    intro u hu
    unfold flow
    linarith [L.cap _ hu, le_abs_self u.2])
  have hj := drop h.lip hab ht h.ij ((h.grad_on (a := a) (b := b) (t := t)).mono
    fun _ hv => hv.2) hd
  linarith

theorem right (L : Lift A) (h : Field H U) (hab : a ≤ b) (ht : 0 ≤ t)
    (he : H (b,0)-H (a,0) = 0) {K ε : ℝ} (hK : 0 ≤ K)
    (hc : ∀ u ∈ triangle, -1/12 - ε - K*u.1 ≤ flow A u) :
    (b-a)*t*(-1/12-ε) - 2*K*t^2 ≤ areaSum (current A U) a b t := by
  have hi := (h.error hab ht).2
  rw [he] at hi
  have le := affine L h hab ht (-K) 0 (-1/12-ε) (by
    intro u hu
    linarith [hc _ hu])
  linarith [mul_le_mul_of_nonneg_left hi hK]

/-- H is the height after insertion. We use just the three bottom
differences and the contact with the affine upper bound on J. -/
structure Inserted (H : Pt → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  first : H (-ρ/12,0) - H (-1/4,0) = -ρ/12-(-1/4)
  last : H (3/4,0) - H (ρ/12,0) = 0
  bottom : ∀ x ∈ Icc (-ρ/12) (ρ/12), H (x,0) = x/2-ρ/24
  plane : ∀ x ∈ Icc (-ρ/12) (ρ/12), ∀ z ∈ Icc (0:ℝ) ρ,
    H (x,z) ≤ x/2-ρ/24-5/12*z

/-- Unnormalised response on the period containing the insertion. -/
def total (A : Pt → ℝ) (U : Pt → Pt) (t : ℝ) := areaSum (current A U) (-1/4) (3/4) t

theorem estimate (L : Lift A) (h : Field H U) (i : Inserted H ρ)
    {ε : ℝ} (he : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc (0:ℝ) ρ,
      (ρ/72 - ε)*t - (4+2*K)*t^2 ≤ total A U t := by
  obtain ⟨K,hK,hc⟩ := L.near he
  refine ⟨K,hK,?_⟩
  intro t ht
  have hab : -1/4 ≤ -ρ/12 := by linarith [i.small]
  have hbc : -ρ/12 ≤ ρ/12 := by linarith [i.pos]
  have hcd : ρ/12 ≤ 3/4 := by linarith [i.small]
  have hmid : H (ρ/12,0) - H (-ρ/12,0) = (ρ/12-(-ρ/12))/2 := by
    rw [i.bottom _ (right_mem_Icc.mpr hbc),i.bottom _ (left_mem_Icc.mpr hbc)]
    ring
  have hf := left L h hab ht.1 i.first
  have hm := middle L h hbc ht.1 hmid (fun x hx => by
    linarith [i.bottom x hx, i.plane x hx t ht])
  have hl := right L h hcd ht.1 i.last hK hc
  unfold total
  rw [add hab (hbc.trans hcd) (h.iq L),add hbc hcd (h.iq L)]
  have hp := mul_nonneg (show 0 ≤ 1-(3/4-ρ/12) by linarith [i.pos]) (mul_nonneg ht.1 he.le)
  linarith

theorem positive (L : Lift A) (h : Field H U) (i : Inserted H ρ) :
    ∃ t, 0 < t ∧ t ≤ ρ ∧ 0 < total A U t := by
  obtain ⟨K,hK,hc⟩ := estimate L h i (show 0 < ρ/144 by linarith [i.pos])
  let t := min ρ ((ρ/288)/(4+2*K))
  have hr := i.pos
  have ht : 0 < t := by unfold t; positivity
  have hρ : t ≤ ρ := min_le_left _ _
  have he : t*(4+2*K) ≤ ρ / 288 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t,ht,hρ,?_⟩
  have hf := hc t ⟨ht.le,hρ⟩
  linarith [mul_le_mul_of_nonneg_right he ht.le,mul_pos hr ht]

/-- Data furnished by the reversed, tilted minimizers for a fixed depth.
The pressures and the weak limit of the observed current are inputs. -/
def FlipData (t I : ℝ) : Prop :=
  ∃ g Q d r a b : ℕ → ℝ,
    (∀ n, 0 < g n) ∧ (∀ n, 0 ≤ -2*g n*Q n + t*(b n-a n)) ∧
    (∀ n, a n = d n-g n*r n) ∧ (∀ n, b n ≤ d n+g n*r n) ∧
    Tendsto r atTop (𝓝 0) ∧ Tendsto Q atTop (𝓝 I)

/-- The geometric corner and the comparison implied by equality cannot coexist. -/
theorem incompatible (L : Lift A) (h : Field H U) (i : Inserted H ρ) :
    ¬ ∀ t, 0 < t → t ≤ ρ → FlipData t (total A U t) := by
  intro cmp
  obtain ⟨t,ht,hρ,hpos⟩ := positive L h i
  obtain ⟨g,Q,d,r,a,b,hg,hflip,hopt,htrial,hr,hQ⟩ := cmp t ht hρ
  exact hpos.not_ge (Corner.flip_limit ht.le g Q d r a b hg hflip hopt htrial hr hQ)

end
end DiamondDimerizationEntropy.StripFlux
