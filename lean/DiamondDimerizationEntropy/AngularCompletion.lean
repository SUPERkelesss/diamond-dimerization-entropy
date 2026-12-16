module

public import DiamondDimerizationEntropy.AngularRigidity
public import DiamondDimerizationEntropy.AngularSupport
import all DiamondDimerizationEntropy.AngularSupport
import all DiamondDimerizationEntropy.AngularRigidity

/-! Complete bounded supporting data and pass the primitive identities
to the continuous angular chart. Only the primal slope is extended
continuously. The dual component retains its almost-everywhere values.
Adapted from AngularCompletion.lean and the first two declarations
of AngularRays.lean in ice-residual-entropy/lean/IceEntropy/
(H. Chen's ice project, December 2026). -/

@[expose] public section
namespace DiamondDimerizationEntropy.AngularCompletion
open AngularSupport AngularRigidity Set MeasureTheory Filter
noncomputable section

def Angular (h : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∃ (f : Chart) (L : ℝ → ℝ → ℝ),
    (∀ s ∈ Icc u v, h s = s * f.p s - f.q s) ∧
    (∀ s ∈ Icc u v, f.E s = L (f.p s) (f.q s)) ∧
    Basic f u v ∧ Supports f L u v ∧
    ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, f.p a ≠ f.p b →
      (f.q a ≠ f.q b ∨ 0 ∈ Icc u v) →
      L ((f.p a + f.p b)/2) ((f.q a + f.q b)/2) < (f.E a + f.E b)/2

variable {h : ℝ → ℝ}

theorem affine {u v : ℝ} (huv : u ≤ v) (ha : Angular h u v) :
    ∃ p q : ℝ, ∀ s ∈ Icc u v, h s = s*p - q := by
  obtain ⟨f,L,rep,cost,basic,support,strict⟩ := ha
  have reg : Regular f u v := by
    apply chain_rule basic
    intro s hs t ht
    have hh := support s hs t ht t ht
    rw [show (f.p t + f.p t)/2 = f.p t by ring,
      show (f.q t + f.q t)/2 = f.q t by ring, ← cost t ht] at hh
    unfold gap
    linarith only [hh]
  refine ⟨f.p u, f.q u, fun s hs => ?_⟩
  obtain ⟨hp,hq⟩ := rigid reg support strict s hs u ⟨le_rfl,huv⟩
  rw [rep s hs, hp, hq]

variable {u v M : ℝ} {K : ℝ → ℝ} {L : Point → ℝ} {B : Set Point} {S : Set ℝ}

def Midpoints (B : Set Point) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, ((x.1+y.1)/2,(x.2+y.2)/2) ∈ B

def Strict (L : Point → ℝ) (B : Set Point) (u v : ℝ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x.1 ≠ y.1 → (x.2 ≠ y.2 ∨ 0 ∈ Icc u v) →
    L ((x.1+y.1)/2,(x.2+y.2)/2) < (L x + L y)/2

theorem line_strict (mid : Midpoints B) (strict : Strict L B u v) :
    LineStrict h L B (Icc u v) := by
  intro s hs p r hn hp hr
  have alt : s*p-h s ≠ s*r-h s ∨ 0 ∈ Icc u v := by
    by_cases he : s = 0
    · exact .inr (he ▸ hs)
    exact .inl fun eq => hn (mul_left_cancel₀ he (sub_left_inj.mp eq))
  rw [show s*((p+r)/2)-h s = (s*p-h s + (s*r-h s))/2 by ring]
  exact ⟨mid _ hp _ hr,strict _ hp _ hr hn alt⟩

theorem angular (huv : u < v) (ch : Continuous h) (ck : Continuous K)
    (cl : Continuous L) (cb : IsClosed B) (mid : Midpoints B) (strict : Strict L B u v)
    (hs : S ⊆ Icc u v) (hd : Icc u v ⊆ closure S)
    (full : ∀ᵐ x ∂volume, x ∈ Icc u v → x ∈ S)
    (f : ℝ → Point) (bound : ∀ x ∈ S, f x ∈ Icc (-M,-M) (M,M))
    (valid : ∀ x ∈ S, Valid h K L B (x,f x))
    (ig : IntervalIntegrable (fun x => (f x).2) volume u v)
    (ph : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, h t - h s = ∫ x in s..t, (f x).1)
    (pk : ∀ s ∈ Icc u v, ∀ t ∈ Icc u v, K t - K s = ∫ x in s..t, (f x).2) :
    Angular h u v := by
  obtain ⟨y,hy,cy,good⟩ := completion ch ck cl cb isCompact_Icc hs hd
    (line_strict mid strict) f isCompact_Icc bound valid
  let clip := fun x : ℝ => max u (min v x)
  have cm : ∀ x, clip x ∈ Icc u v :=
    fun _ => ⟨le_max_left _ _,max_le huv.le (min_le_left _ _)⟩
  let p := fun x => (y (clip x)).1
  let q := fun x => x*p x-h x
  let G := fun x => (y x).2
  have cp : Continuous p := cy.fst.comp_continuous (show Continuous clip by
    unfold clip; fun_prop) cm
  have cq : Continuous q := (continuous_id.mul cp).sub ch
  have ep (x) (hx : x ∈ Icc u v) : p x = (y x).1 := by
    unfold p clip
    rw [min_eq_right hx.2,max_eq_right hx.1]
  have ev (x) (hx : x ∈ Icc u v) : Valid h K L B (x,(p x,G x)) := by
    rw [ep x hx]
    exact (good x hx).2
  have mem (x) (hx : x ∈ Icc u v) : (p x,q x) ∈ B := (ev x hx).1
  have eq (s) (hs' : s ∈ Icc u v) (t) (ht : t ∈ Icc u v) :
      (fun x => (p x,G x)) =ᵐ[volume.restrict (uIoc s t)] f := by
    change ∀ᵐ x ∂volume.restrict (uIoc s t), (p x,G x) = f x
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [full] with x hx hi
    have hx' := uIcc_subset_Icc hs' ht (uIoc_subset_uIcc hi)
    rw [ep x hx']
    exact hy (hx hx')
  have eg (s) (hs' : s ∈ Icc u v) (t) (ht : t ∈ Icc u v) :
      G =ᵐ[volume.restrict (uIoc s t)] (fun x => (f x).2) :=
    (eq s hs' t ht).mono fun _ e => by
      have es := congrArg Prod.snd e
      exact es
  have int (s) (hs' : s ∈ Icc u v) (t) (ht : t ∈ Icc u v) : IntervalIntegrable G volume s t :=
    (ig.mono_set (by rw [uIcc_of_le huv.le]; exact uIcc_subset_Icc hs' ht)).congr_ae
      (eg s hs' t ht).symm
  let c : Chart := ⟨p,q,fun x => L (p x,q x),K,G⟩
  refine ⟨c,fun a b => L (a,b),?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro s _
    change h s = s*p s - (s*p s-h s)
    ring
  · refine ⟨cp,cq,cl.comp (cp.prodMk cq),ck,⟨M,?_⟩,int,?_,?_,?_⟩
    · intro s hsm
      exact ⟨(good s hsm).1.1.2,(good s hsm).1.2.2⟩
    · exact fun s hsm t ht => (int s hsm t ht).continuousOn_mul cp.continuousOn
    · intro s hsm t ht
      exact (pk s hsm t ht).trans (intervalIntegral.integral_congr_ae_restrict
        (eg s hsm t ht).symm)
    · intro s hsm t ht
      have e : p =ᵐ[volume.restrict (uIoc s t)] (fun x => (f x).1) :=
        (eq s hsm t ht).mono fun _ e => by
          have ep' := congrArg Prod.fst e
          exact ep'
      change (t*p t-h t) - (s*p s-h s) = t*p t-s*p s - ∫ x in s..t, p x
      rw [intervalIntegral.integral_congr_ae_restrict e,← ph s hsm t ht]
      ring
  · intro s hsm a ha b hb
    exact (ev s hsm).2 _ (mid _ (mem a ha) _ (mem b hb))
  · intro a ha b hb hn alt
    exact strict _ (mem a ha) _ (mem b hb) hn alt

end
end DiamondDimerizationEntropy.AngularCompletion
