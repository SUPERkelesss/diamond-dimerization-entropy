module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FastSeal.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastAttach
public import DiamondDimerizationEntropy.FastDepth

/-! Uniform sealing at the selected mean and force. A preliminary tilt away from the top vertex costs only a small trace penalty. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Fast
open Finset Mesh Filter Topology Slow Prism Localize
open PairGraph (Tilt domain bulkP)
open scoped BigOperators
noncomputable section

variable {N t H k m : ℕ} [NeZero N] {σ : ℕ → Bool}
  {V W : Flow (ZMod N)} {B g D r h δ ε : ℝ} {q : Penalty (ZMod N)}

theorem pad (v : Scalar σ t B V) (top : ∀ x, V.b t x = B) (a : Interior B g h) (l : t ≤ m) :
    ∃ W, Scalar σ m B W ∧ (∀ x, W.b m x = B) ∧ W.b 0 = V.b 0 ∧
      excess W σ m B g = excess V σ t B g := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  have y := a.trial N (rest σ t) n
  refine ⟨_,concatenate v y.scalar top,fun x => (join_b (V := flat N (rest σ t) B g)
    top n x).trans (y.top x),?_,?_⟩
  · simp [Mesh.join]
  rw [join_cost,excess,excess,flat_cost,sub_self,add_zero]

def CanSealReady (N H : ℕ) [NeZero N] (g D ε δ : ℝ) :=
  ∀ {V : Flow (ZMod N)} {B h : ℝ}, Interior B g h → Scalar up (H*N) B V →
    (∀ k, 0 < k → k ≤ H*N → Ready (V.b k) δ) →
    excess V up (H*N) B g ≤ D →
    ∃ W, Scalar up (H*N) B W ∧ (∀ x, W.b (H*N) x = B) ∧ W.b 0 = V.b 0 ∧
      excess W up (H*N) B g ≤ excess V up (H*N) B g + ε

/-- The upper vertical mark can saturate at one. To ensure space for
a horizontal return current, first mix with a small amount of background,
independently of the height, with no increase in the excess. -/
theorem reserve (a : Interior B g h) (v : Scalar up t B V)
    (p : Tame q D) (hr : 0 < r) (l : r ≤ 1) :
    ∃ U, Scalar up t B U ∧ (∀ k, 0 < k → k ≤ t → Ready (U.b k) (r/2)) ∧
      excess U up t B g ≤ excess V up t B g ∧
      q.cost (U.b 0) ≤ q.cost (V.b 0) + D*(2*r) := by
  let W := flat N up B g
  have w : Trial up t B h W := a.trial N up t
  let U := blend r V W
  have u : Scalar up t B U := by
    refine ⟨⟨?_,blend_ok v.free.ok w.free.ok hr.le l,
      blend_base v.free.base w.free.base hr.le l⟩,?_⟩
    · intro k hk x
      simp only [U,blend,chord,v.free.div k hk,w.free.div k hk,diff]
      ring
    simp only [U,blend,chord,expect_add_distrib,← mul_expect,v.mean,w.mean]
    ring
  refine ⟨U,u,?_,?_,p.close u.free.base (blend_near v.free.base w.free.base hr.le)⟩
  · rintro (_|i) hi hk x
    · omega
    have z : 1/4 + V.b (i+1) x ∈ Set.Icc (0:ℝ) 1 := (v.free.ok i hk x).1 3
    have y := (u.free.ok i hk x).1 3
    change 0 ≤ 1/4 + U.b (i+1) x ∧ _ at y
    refine ⟨by linarith only [y.1],?_⟩
    change (1-r)*V.b (i+1) x + r*B ≤ 3/4-r/2
    linarith only [mul_le_mul_of_nonneg_left z.2 (sub_nonneg.mpr l),
      mul_le_mul_of_nonneg_left (abs_le.mp a.bound).2 hr.le]
  have d := slice_mix v.free.ok w.free.ok hr.le l N g
  unfold W at d
  rw [flat_cost] at d
  have z := mul_le_mul_of_nonneg_left (v.lower g) hr.le
  change excess (blend r V (flat N up B g)) up t B g ≤ _
  unfold excess
  linarith only [d,z]

theorem reserve_sealing (sg : Stable g) (D : ℝ) (he : 0 < ε) (hd : 0 < δ) (hu : δ ≤ 1/2) :
    ∀ᶠ H in atTop, ∀ᶠ N in atTop, ∀ [NeZero N], CanSealReady N H g D ε δ := by
  obtain ⟨u,p,h⟩ := short_return g hd hu he
  filter_upwards [room_to_return sg D p] with H l
  filter_upwards [h] with N c
  intro inst V B j a v fready b
  have hb : |B| < 1/4 := a.margin.trans_lt (sub_lt_self _ a.pos)
  obtain ⟨i,ip,y,o⟩ := l hb v b
  have iy : i ≤ H*N := by omega
  obtain ⟨m,mn,P,d,s,t,q⟩ := c a (fready i ip iy) (v.mass iy) o
  have z : Scalar (rest up i) m B P := d
  have e (x) : V.b i x = P.b 0 x := congrFun s.symm x
  have r := concatenate (cut v iy) z e
  have w (x) : (Mesh.join V i P).b (i+m) x = B := (join_b e m x).trans (t x)
  obtain ⟨W,f,g',o',p'⟩ := pad r w a (show i+m ≤ H*N by omega)
  refine ⟨W,f,g',o'.trans (by simp [Mesh.join]),?_⟩
  rw [p',join_cost]
  exact add_le_add (excess_cut v iy g) q

def CanSeal (N H : ℕ) [NeZero N] (g D ε : ℝ) :=
  ∀ {V : Flow (ZMod N)} {B h : ℝ} {q : Penalty (ZMod N)}, Interior B g h →
    Tame q D → Scalar up (H*N) B V → excess V up (H*N) B g ≤ D →
    ∃ W, Scalar up (H*N) B W ∧ (∀ x, W.b (H*N) x = B) ∧
      score q W up (H*N) B g ≤ score q V up (H*N) B g + ε

theorem sealing (sg : Stable g) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ H in atTop, ∀ᶠ N in atTop, ∀ [NeZero N], CanSeal N H g D ε := by
  obtain ⟨r,p,l,b⟩ := arbitrarily_small (F := fun x => D*(2*x))
    (by fun_prop) (by simpa using half_pos he : D*(2*0) < ε/2) (by norm_num : (0:ℝ) < 1)
  filter_upwards [reserve_sealing sg D (half_pos he) (half_pos p)
    (by linarith only [l] : r/2 ≤ 1/2)] with H y
  filter_upwards [y] with N z
  intro inst V B h q a k v e
  obtain ⟨U,u,f,c,d⟩ := reserve a v k p l
  obtain ⟨W,w,t,s,m⟩ := z a u f (c.trans e)
  refine ⟨W,w,t,?_⟩
  rw [Localize.score,Localize.score,s]
  linarith only [m,c,d,b]

end
end DiamondDimerizationEntropy.Fast
