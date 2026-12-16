module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastFlip.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastVertical

/-! Pulling the negative layers back to positive coordinates preserves the scalar constraints and the unforced cost. The shear cancels in the difference of the two scores. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Localize
open Prism (charge charge_bounds bulk_nonneg jensen mean_mem width)
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

open DiamondBackground (rho)

def down (m k : ℕ) := if k < m then false else true

def rectify (σ : ℕ → Bool) (V : Flow (ZMod N)) : Flow (ZMod N) :=
  ⟨V.b,V.j,fun k x => orient (σ k) (V.q k x)⟩

omit [NeZero N] in
theorem rectify_row (v : V.Admits σ t) (hk : k < t) (x) :
    (rectify σ V).row up k x ∈ domain ∧
    charge ((rectify σ V).row up k x) = charge (V.row σ k x) := by
  have b := v k hk x
  have p := marks_mem.mp b
  have z : (rectify σ V).row up k x ∈ domain := by
    exact marks_mem.mpr ⟨p.1,p.2.1,p.2.2⟩
  refine ⟨z,?_⟩
  change cost true _ _ (orient (σ k) _) = cost (σ k) _ _ _
  cases a : σ k with
  | true => rfl
  | false =>
    have e := cost_neg z
    simp only [rectify,a,orient_false,neg_neg] at e
    exact e.symm

theorem rectified (v : Scalar σ t B V) : Scalar up t B (rectify σ V) := by
  refine ⟨⟨?_,fun k hk x => (rectify_row v.free.ok hk x).1,v.free.base⟩,v.mean⟩
  intro k hk x
  simpa only [rectify,diff,sub_zero,sub_self,add_zero] using v.free.div k hk x

def observed (V : Flow (ZMod N)) (k : ℕ) (B : ℝ) := (𝔼 x, V.q k x)-B/3

def response (V : Flow (ZMod N)) (m : ℕ) (B : ℝ) :=
  (∑ k ∈ range m, observed V k B)/N

theorem row_flip (v : Scalar (down m) t B V) (hk : k < t) (g : ℝ) :
    layer (rectify (down m) V) up k B g - layer V (down m) k B g =
      if k < m then -2*g*observed (rectify (down m) V) k B +
        (DiamondBackground.m B (-g)-DiamondBackground.m B g) else 0 := by
  have e (x) := (rectify_row v.free.ok hk x).2
  simp only [layer,atCost,expect_sub_distrib,← mul_expect,e,floorCost,up,orient_true,observed]
  split
  · next h =>
      simp only [rectify,down,ite_eq_left h,orient_false,expect_neg_distrib]
      ring
  next h =>
    simp only [rectify,down,ite_eq_right h,orient_true,sub_self]

theorem flip (v : Scalar (down m) t B V) (h : m ≤ t) (g : ℝ) (q : Penalty (ZMod N)) :
    score q (rectify (down m) V) up t B g - score q V (down m) t B g =
      -2*g*response (rectify (down m) V) m B +
        m*(DiamondBackground.m B (-g)-DiamondBackground.m B g)/N := by
  rw [score,score,show (rectify (down m) V).b 0 = V.b 0 from rfl,add_sub_add_right_eq_sub,
    layers,layers,← sub_div,← sum_sub_distrib]
  have f : (range t).filter (fun k => k < m) = range m := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [sum_congr rfl (fun k hk => row_flip v (mem_range.mp hk) g),← sum_filter,f,
    sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,response]
  ring

end
end DiamondDimerizationEntropy.Fast
