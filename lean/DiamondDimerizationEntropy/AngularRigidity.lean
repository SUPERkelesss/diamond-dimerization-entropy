module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Adapted from ice-residual-entropy/lean/IceEntropy/AngularRigidity.lean
(H. Chen's ice project, December 2026). The coordinate called q here
is p + j for the diamond dimer and the angular coordinate is t = s + 1.

We work on a compact angular interval. Continuous representatives can be
extended outside the interval by constants. The hypotheses are the
integrated identities of Lemma 1 after the bounded support and continuous
slope arguments, plus the subgradient inequality. The density can have
flat chords in the horizontal direction in the one-sided cases.
-/

public section
namespace DiamondDimerizationEntropy.AngularRigidity
open MeasureTheory Set
noncomputable section

/-- Slope coordinates p and q, cost E, combined dual component K and
a bounded representative G of its derivative. -/
structure Chart where
  p : ℝ → ℝ
  q : ℝ → ℝ
  E : ℝ → ℝ
  K : ℝ → ℝ
  G : ℝ → ℝ

/-- All regularity assumptions concern just the angular chart. -/
structure Basic (f : Chart) (u v : ℝ) : Prop where
  cp : Continuous f.p
  cq : Continuous f.q
  cE : Continuous f.E
  cK : Continuous f.K
  bound : ∃ M, ∀ s ∈ Icc u v, f.G s ∈ Icc (-M) M
  iG : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, IntervalIntegrable f.G volume s t
  ipG : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
    IntervalIntegrable (fun x => f.p x * f.G x) volume s t
  prim : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, f.K t - f.K s = ∫ x in s..t, f.G x
  slope : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
    f.q t - f.q s = t * f.p t - s * f.p s - ∫ x in s..t, f.p x

/-- The integrated chain rule, derived below. -/
structure Regular (f : Chart) (u v : ℝ) extends Basic f u v where
  action : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v,
    f.E t - f.p t * f.K t - (f.E s - f.p s * f.K s) = -(∫ x in s..t, f.p x * f.G x)

/-- The cost minus the candidate supporting plane based at angle s. -/
def gap (f : Chart) (s g t : ℝ) :=
  f.E t - f.E s - (f.K s - s*g) * (f.p t - f.p s) - g * (f.q t - f.q s)

variable {f : Chart} {u v a b s t : ℝ}

def defect (f : Chart) (s t : ℝ) :=
  f.E t - f.p t * f.K t - (f.E s - f.p s * f.K s) + ∫ x in s..t, f.p x * f.G x

private theorem split_gap (h : Basic f u v) (hs : s ∈ Icc u v) (ht : t ∈ Icc u v)
    (g : ℝ) : gap f s g t = defect f s t +
      ∫ r in s..t, (f.p t - f.p r) * (f.G r - g) := by
  have ip := h.cp.intervalIntegrable s t (μ := volume)
  have ih := h.iG s hs t ht
  have ix := h.ipG s hs t ht
  have ec : IntervalIntegrable (fun _ : ℝ => f.p t) volume s t :=
    intervalIntegrable_const
  have ex : (fun r => (f.p t - f.p r) * (f.G r - g)) =
      fun r => (f.p t * f.G r - f.p r * f.G r) - (f.p t - f.p r) * g := by
    funext r
    ring
  rw [ex, intervalIntegral.integral_sub ((ih.const_mul _).sub ix) ((ec.sub ip).mul_const _),
    intervalIntegral.integral_sub (ih.const_mul _) ix, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub ec ip,
    intervalIntegral.integral_const, smul_eq_mul, ← h.prim s hs t ht]
  unfold gap
  rw [h.slope s hs t ht]
  unfold defect
  ring

/-- A local estimate for the additive defect of the chain rule. Only
continuity of p is used. In particular no derivative of p is taken. -/
theorem small_error (h : Basic f u v)
    (support : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, 0 ≤ gap f s (f.G s) t)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, |t-s| < δ →
      0 ≤ defect f s t + ε * |t-s| := by
  obtain ⟨M,hM⟩ := h.bound
  let B := 2*|M|+1
  have pos : 0 < B := by unfold B; positivity
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cp.continuousOn)
      (ε/B) (div_pos he pos)
  refine ⟨δ,hd,fun s hs t ht hst => ?_⟩
  have hb (r) (hr : r ∈ uIoc s t) : ‖(f.p t - f.p r)*(f.G r - f.G s)‖ ≤ ε := by
    have hr' := uIoc_subset_uIcc hr
    have hin := uIcc_subset_Icc hs ht hr'
    have close : dist t r < δ := by
      have hrt := Real.dist_le_of_mem_uIcc (right_mem_uIcc (a := s) (b := t)) hr'
      rw [Real.dist_eq s t,abs_sub_comm s t] at hrt
      exact hrt.trans_lt hst
    have hl := hδ t ht r hin close
    rw [Real.dist_eq] at hl
    have hg : |f.G r - f.G s| ≤ B := by
      rw [abs_sub_le_iff]
      unfold B
      have e := hM s hs
      have e' := hM r hin
      constructor <;> linarith [e.1,e.2,e'.1,e'.2,le_abs_self M]
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg hl.le hg (abs_nonneg _) pos.le).trans_eq (div_mul_cancel₀ ε pos.ne')
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at hi
  have hx := support s hs t ht
  rw [split_gap h hs ht] at hx
  linarith only [hx,(abs_le.mp hi).2]

/-- Halving a directed interval transports a bound proportional to
length to any scale, with exactly the same constant. -/
private theorem global_error (h : Basic f u v) (ε δ : ℝ) (hd : 0 < δ)
    (small : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, |t-s| < δ →
      0 ≤ defect f s t + ε * |t-s|) (hs : s ∈ Icc u v) (ht : t ∈ Icc u v) :
    0 ≤ defect f s t + ε * |t-s| := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd
    (show 0 < |t-s|+1 by positivity)) (show (1:ℝ)/2 < 1 by norm_num)
  have hl : (1/2 : ℝ)^n * |t-s| < δ := by
    have hh := (lt_div_iff₀ (show 0 < |t-s|+1 by positivity)).mp hn
    linarith [show 0 < (1/2 : ℝ)^n by positivity]
  clear hn
  induction n generalizing s t with
  | zero =>
    simp only [pow_zero,one_mul] at hl
    exact small s hs t ht hl
  | succ n ih =>
    let m := (s+t)/2
    have hm : m ∈ Icc u v := by
      unfold m
      constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
    have h₁ : |m-s| = |t-s|/2 := by
      rw [show m-s = (t-s)/2 by unfold m; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₂ : |t-m| = |t-s|/2 := by
      rw [show t-m = (t-s)/2 by unfold m; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [pow_succ] at hl
    have lo := ih hs hm (by rw [h₁]; linarith only [hl])
    have up := ih hm ht (by rw [h₂]; linarith only [hl])
    rw [h₁] at lo
    rw [h₂] at up
    have add := intervalIntegral.integral_add_adjacent_intervals
      (h.ipG s hs m hm) (h.ipG m hm t ht)
    unfold defect at *
    linarith only [lo,up,add]

/-- The integral chain rule follows from the integrated slope and dual
equations and the support inequality at pairs of observed gradients. -/
theorem chain_rule (h : Basic f u v)
    (support : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, 0 ≤ gap f s (f.G s) t) :
    Regular f u v := by
  have good (s) (hs : s ∈ Icc u v) (t) (ht : t ∈ Icc u v) : 0 ≤ defect f s t := by
    apply le_of_forall_pos_le_add
    intro e he
    let ε := e/(|t-s|+1)
    have he' : 0 < ε := by unfold ε; positivity
    obtain ⟨δ,hd,hδ⟩ := small_error h support ε he'
    have est := global_error h ε δ hd hδ hs ht
    have eq : ε*(|t-s|+1) = e := div_mul_cancel₀ _ (by positivity)
    linarith only [est,eq,he']
  refine ⟨h,fun s hs t ht => ?_⟩
  have l := good s hs t ht
  have r := good t ht s hs
  unfold defect at l r
  rw [intervalIntegral.integral_symm] at r
  linarith only [l,r]

/-- Exact oriented integral remainder. It holds even at a limiting
support for which g may differ from the chosen representative G(s). -/
theorem remainder (h : Regular f u v) (hs : s ∈ Icc u v) (ht : t ∈ Icc u v)
    (g : ℝ) : gap f s g t = ∫ r in s..t, (f.p t - f.p r) * (f.G r - g) := by
  rw [split_gap h.toBasic hs ht]
  unfold defect
  rw [h.action s hs t ht,neg_add_cancel,zero_add]

/-- A point of the closed supporting graph. The second coordinate
need not equal G(s) on the boundary of the graph. -/
def graph (f : Chart) (a b : ℝ) : Set (ℝ × ℝ) :=
  closure ((fun x => (x,f.G x)) '' Icc a b)

theorem endpoint_contact (h : Regular f u v) (hab : a ≤ b)
    (hi : Icc a b ⊆ Icc u v)
    (order : (∀ x ∈ Icc a b, f.p a ≤ f.p x ∧ f.p x ≤ f.p b) ∨
             (∀ x ∈ Icc a b, f.p b ≤ f.p x ∧ f.p x ≤ f.p a)) :
    ∃ z ∈ graph f a b, gap f z.1 z.2 a ≤ 0 ∧ gap f z.1 z.2 b ≤ 0 := by
  obtain ⟨M,hM⟩ := h.bound
  let B := Icc a b ×ˢ Icc (-M) M
  have hb : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hiB : (fun x => (x,f.G x)) '' Icc a b ⊆ B := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx,hM x (hi hx)⟩
  have hc : IsCompact (graph f a b) := hb.closure_of_subset hiB
  have hB : graph f a b ⊆ B := closure_minimal hiB hb.isClosed
  have he (x) (hx : x ∈ Icc a b) : (x,f.G x) ∈ graph f a b :=
    subset_closure (mem_image_of_mem _ hx)
  have hn : (graph f a b).Nonempty := ⟨_,he a ⟨le_rfl,hab⟩⟩
  have choose : ∃ z ∈ graph f a b, ∀ x ∈ Icc a b,
      0 ≤ (f.p a - f.p x)*(f.G x-z.2) ∧ (f.p b - f.p x)*(f.G x-z.2) ≤ 0 := by
    rcases order with inc|dec
    · obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hn continuous_snd.continuousOn
      refine ⟨z,hz,fun x hx => ?_⟩
      have hg : f.G x ≤ z.2 := hm (he x hx)
      exact ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (inc x hx).1) (sub_nonpos.mpr hg),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (inc x hx).2) (sub_nonpos.mpr hg)⟩
    · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn continuous_snd.continuousOn
      refine ⟨z,hz,fun x hx => ?_⟩
      have hg : z.2 ≤ f.G x := hm (he x hx)
      exact ⟨mul_nonneg (sub_nonneg.mpr (dec x hx).2) (sub_nonneg.mpr hg),
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (dec x hx).1) (sub_nonneg.mpr hg)⟩
  obtain ⟨z,hz,hsign⟩ := choose
  have h₁ : z.1 ∈ Icc a b := (hB hz).1
  refine ⟨z,hz,?_,?_⟩
  · rw [remainder h (hi h₁) (hi ⟨le_rfl,hab⟩), intervalIntegral.integral_symm]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg h₁.1
      (fun x hx => (hsign x ⟨hx.1,hx.2.trans h₁.2⟩).1))
  · rw [remainder h (hi h₁) (hi ⟨hab,le_rfl⟩)]
    have i : 0 ≤ ∫ x in z.1..b, -((f.p b - f.p x)*(f.G x-z.2)) :=
      intervalIntegral.integral_nonneg h₁.2
        (fun x hx => neg_nonneg.mpr (hsign x ⟨h₁.1.trans hx.1,hx.2⟩).2)
    rw [intervalIntegral.integral_neg] at i
    exact neg_nonneg.mp i

/-- Endpoint increments on a one-sided angular interval. The integrated
slope identity excludes equal q even if L is flat on a horizontal edge. -/
theorem distinct (h : Regular f u v) (hab : a ≤ b)
    (hi : Icc a b ⊆ Icc u v) (hside : 0 < a ∨ b < 0)
    (order : (f.p a < f.p b ∧ ∀ x ∈ Icc a b, f.p a ≤ f.p x ∧ f.p x ≤ f.p b) ∨
             (f.p b < f.p a ∧ ∀ x ∈ Icc a b, f.p b ≤ f.p x ∧ f.p x ≤ f.p a)) :
    f.q a ≠ f.q b := by
  have pq := h.slope a (hi ⟨le_rfl,hab⟩) b (hi ⟨hab,le_rfl⟩)
  have bounds {d e : ℝ} (hd : ∀ x ∈ Icc a b, d ≤ f.p x ∧ f.p x ≤ e) :
      (b-a)*d ≤ (∫ x in a..b, f.p x) ∧ (∫ x in a..b, f.p x) ≤ (b-a)*e := by
    have lo := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (h.cp.intervalIntegrable a b (μ := volume)) (fun x hx => (hd x hx).1)
    have up := intervalIntegral.integral_mono_on hab (h.cp.intervalIntegrable a b (μ := volume))
      intervalIntegrable_const (fun x hx => (hd x hx).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at lo up
    exact ⟨lo,up⟩
  intro eq
  rcases order with ⟨hlt,he⟩ | ⟨hlt,he⟩
  · obtain ⟨lo,up⟩ := bounds he
    rcases hside with h₁|h₂
    · linarith only [pq,eq,up,mul_lt_mul_of_pos_left hlt h₁]
    · linarith only [pq,eq,lo,mul_lt_mul_of_neg_left hlt h₂]
  · obtain ⟨lo,up⟩ := bounds he
    rcases hside with h₁|h₂
    · linarith only [pq,eq,lo,mul_lt_mul_of_pos_left hlt h₁]
    · linarith only [pq,eq,up,mul_lt_mul_of_neg_left hlt h₂]

/-- The only supporting-plane tests needed are at midpoints of pairs of
slopes. L may denote an arbitrary extension outside its feasible set. -/
def Supports (f : Chart) (L : ℝ → ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ s ∈ Icc u v, ∀ a ∈ Icc u v, ∀ b ∈ Icc u v,
    f.E s + (f.K s - s * f.G s) * ((f.p a + f.p b)/2 - f.p s) +
      f.G s * ((f.q a + f.q b)/2 - f.q s) ≤ L ((f.p a + f.p b)/2) ((f.q a + f.q b)/2)

variable {L : ℝ → ℝ → ℝ}

/-- If the two extremal slopes occur in order at the ends, their
midpoint cost is at least the average of their costs. -/
theorem contact (h : Regular f u v) (hs : Supports f L u v)
    (hab : a ≤ b) (hi : Icc a b ⊆ Icc u v)
    (order : (∀ x ∈ Icc a b, f.p a ≤ f.p x ∧ f.p x ≤ f.p b) ∨
             (∀ x ∈ Icc a b, f.p b ≤ f.p x ∧ f.p x ≤ f.p a)) :
    (f.E a + f.E b)/2 ≤ L ((f.p a + f.p b)/2) ((f.q a + f.q b)/2) := by
  let P := (f.p a + f.p b)/2
  let Q := (f.q a + f.q b)/2
  let A := fun z : ℝ × ℝ => f.E z.1 + (f.K z.1 - z.1 * z.2) * (P - f.p z.1) +
      z.2 * (Q - f.q z.1)
  have c : Continuous A := ((h.cE.comp continuous_fst).add
    (((h.cK.comp continuous_fst).sub (continuous_fst.mul continuous_snd)).mul
      (continuous_const.sub (h.cp.comp continuous_fst)))).add
    (continuous_snd.mul (continuous_const.sub (h.cq.comp continuous_fst)))
  have g : graph f a b ⊆ {z | A z ≤ L P Q} := by
    refine closure_minimal ?_ (isClosed_le c continuous_const)
    rintro _ ⟨x,hx,rfl⟩
    exact hs x (hi hx) a (hi ⟨le_rfl,hab⟩) b (hi ⟨hab,le_rfl⟩)
  obtain ⟨z,hz,lo,up⟩ := endpoint_contact h hab hi order
  have hz' : A z ≤ L P Q := g hz
  unfold gap at lo up
  unfold A P Q at hz'
  linarith only [lo,up,hz']

/-- Rigidity on a compact sector. A strict midpoint inequality suffices
for distinct p. On a one-sided sector
it suffices for slopes differing in both coordinates. -/
theorem rigid (h : Regular f u v) (hs : Supports f L u v)
    (strict : ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, f.p a ≠ f.p b →
      (f.q a ≠ f.q b ∨ (0 ∈ Icc u v)) →
      L ((f.p a + f.p b)/2) ((f.q a + f.q b)/2) < (f.E a + f.E b)/2)
    (x : ℝ) (hx : x ∈ Icc u v) (y : ℝ) (hy : y ∈ Icc u v) :
    f.p x = f.p y ∧ f.q x = f.q y := by
  have forbid {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Icc u v) (hb : b ∈ Icc u v)
      (order : (f.p a < f.p b ∧ ∀ t ∈ Icc a b, f.p a ≤ f.p t ∧ f.p t ≤ f.p b) ∨
               (f.p b < f.p a ∧ ∀ t ∈ Icc a b, f.p b ≤ f.p t ∧ f.p t ≤ f.p a)) :
      False := by
    have hi : Icc a b ⊆ Icc u v := Icc_subset_Icc ha.1 hb.2
    have hne : f.p a ≠ f.p b := order.elim (fun e => e.1.ne) (fun e => e.1.ne')
    have hq : f.q a ≠ f.q b ∨ (0 ∈ Icc u v) := by
      by_cases z : 0 ∈ Icc u v
      · exact .inr z
      left
      apply distinct h hab hi _ order
      by_contra! h'
      exact z ⟨ha.1.trans h'.1,h'.2.trans hb.2⟩
    exact not_lt_of_ge (contact h hs hab hi (order.imp And.right And.right))
      (strict a ha b hb hne hq)
  obtain ⟨r,hr,hrm⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ h.cp.continuousOn
  obtain ⟨t,ht,htm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ h.cp.continuousOn
  have eq : f.p t ≤ f.p r := by
    by_contra! hne
    rcases le_total r t with hrt|htr
    · have hi := Icc_subset_Icc hr.1 ht.2
      exact forbid hrt hr ht (.inl ⟨hne,fun w hw => ⟨hrm (hi hw),htm (hi hw)⟩⟩)
    · have hi := Icc_subset_Icc ht.1 hr.2
      exact forbid htr ht hr (.inr ⟨hne,fun w hw => ⟨hrm (hi hw),htm (hi hw)⟩⟩)
  have hp (z) (hz : z ∈ Icc u v) : f.p z = f.p r :=
    le_antisymm ((htm hz).trans eq) (hrm hz)
  have hi : uIcc x y ⊆ Icc u v :=
    Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have he : (∫ z in x..y, f.p z) = ∫ _ in x..y, f.p r :=
    intervalIntegral.integral_congr (fun z hz => hp z (hi hz))
  have hq := h.slope x hx y hy
  rw [hp x hx,hp y hy,he,intervalIntegral.integral_const,smul_eq_mul] at hq
  exact ⟨(hp x hx).trans (hp y hy).symm,by linarith⟩

end
end DiamondDimerizationEntropy.AngularRigidity
