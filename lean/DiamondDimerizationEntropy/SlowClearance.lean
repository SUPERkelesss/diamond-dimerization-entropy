module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SlowClearance.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SlowMargins
public import DiamondDimerizationEntropy.LocalChoice

/-! Choose the window fraction before the slow period. The resulting length conditions are independent of the microscopic resolution. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open scoped BigOperators
noncomputable section

variable {A H N p T d n : ℕ} [NeZero A] [NeZero N] {b : ZMod (A^11) → ℝ}
  {v : Space (A^11) N → ℝ} {U : Flow (Space (A^11) N)}
  {κ ι γ ζ η α D δ a c g B r K : ℝ}

structure Radius (p : ℕ) (ι δ κ : ℝ) : Prop where
  pos : 0 < p
  odd : Odd p
  tiny : 1/(p:ℝ) ≤ κ^2
  strict : 0 < κ
  le : κ ≤ δ
  loss : 68*κ/ι ≤ δ

theorem radius (i : 0 < ι) (u : ι ≤ 1) (e : 0 < δ) : ∃ p κ, Radius p ι δ κ := by
  let κ := ι*δ/68
  have k : 0 < κ := by unfold κ; positivity
  obtain ⟨p,h,l⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).eventually
      (gt_mem_nhds (sq_pos_of_pos k)))).exists
  have b : 1/((↑(2*p+1:ℕ)):ℝ) ≤ κ^2 :=
    (one_div_le_one_div_of_le (by positivity : 0 < (p:ℝ))
      (Nat.cast_le.mpr (by omega : p ≤ 2*p+1))).trans l.le
  refine ⟨2*p+1,κ,by omega,⟨p,rfl⟩,b,k,?_,?_⟩
  · unfold κ
    linarith only [mul_le_mul_of_nonneg_right u e.le,e]
  exact le_of_eq (by unfold κ; field_simp)

structure Clearance (A H p : ℕ) (r K c g ι κ : ℝ) : Prop where
  scales : Scales A H r K
  pos : 0 < ι
  tiny : ι ≤ 1
  height : 2*H/(A:ℝ)^4 ≤ ι
  correction : 8*H*K/(A:ℝ)^4 ≤ ι
  block : 4/(A:ℝ)^4 ≤ 1/(p:ℝ)*ι
  contract : shrink A r ≤ ι
  rim : 16/(A:ℝ)^7 ≤ 1/(p:ℝ)*ι
  work : loss A r c g ≤ 1/(p:ℝ)*ι
  wash : ↑(A^9)/(↑(A^11):ℝ) ≤ κ^2

theorem small_power (x : ℝ) (i : 0 < ι) {q : ℕ} (hq : q ≠ 0) :
    ∀ᶠ A : ℕ in atTop, x/(A:ℝ)^q ≤ ι := by
  have t : Tendsto (fun A : ℕ => (A:ℝ)^q) atTop atTop :=
    (tendsto_pow_atTop hq).comp tendsto_natCast_atTop_atTop
  exact ((t.const_div_atTop x).eventually (gt_mem_nhds i)).mono fun _ y => y.le

theorem clearance (t : Plan H g D (g^2) r K γ α ι) (e : Radius p ι δ κ) (c : ℝ) :
    ∀ᶠ A in atTop, Clearance A H p r K c g ι κ := by
  have hr := t.pos
  have hp := e.pos
  have i := t.second
  have l : 0 < 1/(p:ℝ)*ι := by positivity
  have large : Tendsto (fun A : ℕ => A*r^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*K)),
    large.eventually (eventually_ge_atTop (1024*(H:ℝ)*K)),
    small_power (2*H) i (by decide : 4 ≠ 0),small_power (8*H*K) i (by decide : 4 ≠ 0),
    small_power 4 l (by decide : 4 ≠ 0),small_power (4*r) i (by decide : 12 ≠ 0),
    small_power 16 l (by decide : 7 ≠ 0),small_power ((5+4*r)*(|c|+|g|)) l one_ne_zero,
    small_power 1 (sq_pos_of_pos e.strict) (by decide : 2 ≠ 0)]
    with A ha a f h b u v w y z
  refine ⟨⟨t.pos,t.small.trans (by norm_num),t.k,a,t.margin,f⟩,i,t.finer.trans t.tiny,
    h,b,u,v,w,?_,?_⟩
  · rwa [loss,div_mul_eq_mul_div,← pow_one (A:ℝ)]
  refine le_trans (le_of_eq ?_) z
  push_cast
  have : 0 < (A:ℝ) := Nat.cast_pos.mpr ha
  field_simp

end
end DiamondDimerizationEntropy.Slow
