module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FunProp

/-!
Continuous angular slopes from bounded supporting planes. Adapted from
ice-residual-entropy/lean/IceEntropy/AngularSupport.lean (H. Chen's ice
project, December 2026).

Use (s,p,g) as graph coordinates. The other slope is q=s*p-h(s)
and the first component of the supporting plane is K(s)-s*g.
Take continuous extensions of h,K outside the compact interval and
of the density L outside the triangle, for example by clipping.
The dual component g need not be continuous.
-/

public section
namespace DiamondDimerizationEntropy.AngularSupport
open Set
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Datum := ℝ × Point

/-- The first coordinate of z.2 is p, the second is the dual component g. -/
def slope (h : ℝ → ℝ) (z : Datum) : Point :=
  (z.2.1,z.1*z.2.1-h z.1)

/-- The two-variable supporting plane evaluated at r. -/
def plane (h K : ℝ → ℝ) (L : Point → ℝ) (z : Datum) (r : Point) : ℝ :=
  L (slope h z) + (K z.1-z.1*z.2.2)*(r.1-z.2.1) + z.2.2*(r.2-(slope h z).2)

def Valid (h K : ℝ → ℝ) (L : Point → ℝ) (B : Set Point) (z : Datum) : Prop :=
  slope h z ∈ B ∧ ∀ r ∈ B, plane h K L z r ≤ L r

variable {h K : ℝ → ℝ} {L : Point → ℝ} {B : Set Point} {I S : Set ℝ}

/-- Strict midpoint inequality along each feasible angular line. -/
def LineStrict (h : ℝ → ℝ) (L : Point → ℝ) (B : Set Point) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ p r : ℝ, p ≠ r → (p,s*p-h s) ∈ B → (r,s*r-h s) ∈ B →
    ((p+r)/2,s*((p+r)/2)-h s) ∈ B ∧
    L ((p+r)/2,s*((p+r)/2)-h s) < (L (p,s*p-h s) + L (r,s*r-h s))/2

theorem unique (strict : LineStrict h L B I) {s : ℝ} (hs : s ∈ I) {a b : Point}
    (ha : Valid h K L B (s,a)) (hb : Valid h K L B (s,b)) : a.1 = b.1 := by
  by_contra ne
  obtain ⟨hm,lt⟩ := strict s hs a.1 b.1 ne ha.1 hb.1
  have pa := ha.2 _ hm
  have pb := hb.2 _ hm
  unfold plane slope at pa pb
  dsimp only at pa pb
  linarith only [pa,pb,lt]

theorem valid_closed (ch : Continuous h) (ck : Continuous K) (cl : Continuous L)
    (cb : IsClosed B) : IsClosed {z | Valid h K L B z} := by
  have cs : Continuous (slope h) := by unfold slope; fun_prop
  have c1 : IsClosed {z | slope h z ∈ B} := cb.preimage cs
  have c2 : IsClosed {z | ∀ r ∈ B, plane h K L z r ≤ L r} := by
    rw [ofPred_forall]
    refine isClosed_iInter (fun r => ?_)
    rw [ofPred_forall]
    refine isClosed_iInter (fun _ => ?_)
    have cp : Continuous (fun z => plane h K L z r) := by unfold plane; fun_prop
    exact isClosed_le cp continuous_const
  exact c1.inter c2

/-- A compact graph over I with a single-valued first output coordinate
has continuous first output, regardless of the other coordinate. -/
theorem projection {T : Set Datum} (hc : IsCompact T) (f : ℝ → Point)
    (hf : ∀ x ∈ I, (x,f x) ∈ T)
    (hu : ∀ x ∈ I, ∀ y : Point, (x,y) ∈ T → y.1 = (f x).1) :
    ContinuousOn (fun x => (f x).1) I := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have c : Continuous (fun z : Datum => z.2.1) := continuous_fst.comp continuous_snd
  refine ⟨_, ((hc.inter_right (hC.preimage c)).image continuous_fst).isClosed,?_⟩
  ext x
  constructor
  · rintro ⟨hy,hx⟩
    exact ⟨⟨(x,f x),⟨hf x hx,hy⟩,rfl⟩,hx⟩
  · rintro ⟨⟨⟨t,y⟩,⟨hz,hy⟩,rfl⟩,ht⟩
    refine ⟨?_,ht⟩
    change (f t).1 ∈ C
    rw [← hu t ht y hz]
    exact hy

/-- Extend valid bounded data on a dense set S to all angles of the
compact interval I. No value on S is changed. The extension of the
gradient is continuous and the same bounds still hold. -/
theorem completion (ch : Continuous h) (ck : Continuous K) (cl : Continuous L)
    (cb : IsClosed B) (ci : IsCompact I) (hs : S ⊆ I) (hd : I ⊆ closure S)
    (strict : LineStrict h L B I) (f : ℝ → Point) {R : Set Point}
    (cr : IsCompact R) (hr : ∀ x ∈ S, f x ∈ R)
    (valid : ∀ x ∈ S, Valid h K L B (x,f x)) :
    ∃ y : ℝ → Point, EqOn y f S ∧
      ContinuousOn (fun x => slope h (x,y x)) I ∧
      ∀ x ∈ I, y x ∈ R ∧ Valid h K L B (x,y x) := by
  let T := closure ((fun x => (x,f x)) '' S)
  have hin : (fun x => (x,f x)) '' S ⊆ I ×ˢ R := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hs hx,hr x hx⟩
  have ct : IsCompact T := (ci.prod cr).closure_of_subset hin
  have sub : T ⊆ I ×ˢ R := closure_minimal hin (ci.prod cr).isClosed
  have good : T ⊆ {z | Valid h K L B z} := by
    refine closure_minimal ?_ (valid_closed ch ck cl cb)
    rintro _ ⟨x,hx,rfl⟩
    exact valid x hx
  have orig (x) (hx : x ∈ S) : (x,f x) ∈ T := subset_closure (mem_image_of_mem _ hx)
  have all : I ⊆ Prod.fst '' T := hd.trans (closure_minimal
    (fun x hx => ⟨(x,f x),orig x hx,rfl⟩) (ct.image continuous_fst).isClosed)
  have fibre (x) (hx : x ∈ I) : ∃ y : Point, (x,y) ∈ T ∧ (x ∈ S → y = f x) := by
    by_cases hxs : x ∈ S
    · exact ⟨f x,orig x hxs,fun _ => rfl⟩
    · obtain ⟨⟨s,y⟩,ht,rfl⟩ := all hx
      exact ⟨y,ht,fun p => (hxs p).elim⟩
  choose! y hy he using fibre
  have cp := projection ct y hy
    (fun x hx b hb => unique strict hx (good hb) (good (hy x hx)))
  refine ⟨y,fun x hx => he x (hs hx) hx,?_,fun x hx => ⟨(sub (hy x hx)).2,good (hy x hx)⟩⟩
  exact cp.prodMk ((continuousOn_id.mul cp).sub ch.continuousOn)

end
end DiamondDimerizationEntropy.AngularSupport
