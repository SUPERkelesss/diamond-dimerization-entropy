module

public import DiamondDimerizationEntropy.SwitchPatch
@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (bulkP)
open DiamondDimerizationEntropy.Blocks (axis)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {U V : Flow G} {T N t : ℕ} {K f b g : G → ℝ} {σ τ : ℕ → Bool}
  {β r ε δ M C h D η : ℝ}

theorem switch_prefix (u : Free x y 1 σ t U) (eq : ∀ i < t, σ i = τ i) :
    Free x y 1 τ t U ∧ energy U τ t = energy U σ t := by
  have e (i) (hi : i < t) : U.row τ i = U.row σ i := by
    funext p
    rw [Flow.row,Flow.row,eq i hi]
  exact ⟨⟨u.div,fun i hi => (e i hi).symm ▸ u.ok i hi,u.base⟩,
    sum_congr rfl fun i hi => expect_congr rfl fun p _ => by rw [e i (mem_range.mp hi)]⟩

theorem net_cut (a : Free x y 1 σ T U) (ht : t ≤ T) (N : ℕ) (f : G → ℝ) :
    net N U σ T f ≤ net N U σ t f :=
  sub_le_sub_left (div_le_div_of_nonneg_right (a.ok.energy_mono ht) (Nat.cast_nonneg _)) _

omit [AddCommGroup G] in
theorem net_join (N t T : ℕ) (U V : Flow G) (σ : ℕ → Bool) (f : G → ℝ) :
    net N (join U t V) σ (t+T) f =
      net N U σ t f - energy V (rest σ t) T / N := by
  rw [net,net,join_energy,add_div,← sub_sub]
  simp only [gain,join,ite_eq_left (Nat.zero_le t)]

theorem Kernel.net_le (a : Kernel x y β K) (u : Free x y 1 τ t U)
    (app : Approx K f δ) (N : ℕ) :
    net N U τ t f ≤ net N (smooth K U) τ t f + δ := by
  unfold net
  linarith only [(abs_le.mp (Kernel.gain_near u.base app)).1,
    div_le_div_of_nonneg_right (a.energy_le u.ok) (Nat.cast_nonneg (α:=ℝ) N)]

theorem splice [NeZero N] (u : Free x y 1 τ t U) (v : Sealed x y 1 (rest τ t) T V)
    (ht : t ≤ N) (rr : 0 < r) (rr' : r ≤ 1) (hf : ∀ p, |f p| ≤ C)
    (hb : ∀ p, |V.b 0 p - U.b t p| ≤ r/8) :
    ∃ W, Free x y 1 τ T W ∧
      net N U τ t f - energy V (rest τ t) T/N ≤ net N W τ T f + r*(2*C+bulkP 0) := by
  let b := V.b 0 - U.b t
  let Z := (addTrace U b).scale (1-r)
  obtain ⟨l,k⟩ := patch_cost (b:=b) u ht rr rr' hf hb
  have seam (p) : Z.b t p = (V.scale (1-r)).b 0 p := by
    simp [Z,b,Flow.scale,addTrace]
  have w := l.join (v.scale rr.le rr').toFree seam
  have len : T ≤ t+T := Nat.le_add_left _ _
  refine ⟨_,w.cut len,?_⟩
  have j := net_cut w len N f
  rw [net_join] at j
  linarith only [k,j,div_le_div_of_nonneg_right (v.ok.energy_scale rr.le rr') (res_pos N).le]

theorem switch_value [NeZero N] (u : Sealed x y 1 σ T U)
    (ht : t ≤ N) (len : t ≤ T) (eq : ∀ i < t, σ i = τ i)
    (hf : ∀ p, |f p| ≤ C) (pos : 0 ≤ net N U σ T f)
    (a : Kernel x y β K) (app : Approx K f δ)
    (bound : ∀ p, K p ≤ M) (size : N*β ≤ M) (hm : 1 ≤ M)
    (rr : 0 < r) (rr' : r ≤ 1) (hh : 0 < h)
    (pays : M*(C+η) ≤ h*(r/8)^2)
    (same : SamePrice N x y (rest τ t) (rest σ t) T (M*(4*h)) η) :
    ∃ W, Free x y 1 τ T W ∧
      net N U σ T f ≤ net N W τ T f + r*(2*C+bulkP 0) + 2*δ + η := by
  obtain ⟨Z,z,seam,cost⟩ := u.split len
  have front := u.toFree.cut len
  obtain ⟨u',e⟩ := switch_prefix front eq
  have cut : net N U σ T f = net N U τ t f - energy Z (rest σ t) T / N := by
    rw [net,net,e,cost,add_div,sub_sub]
  have cheap : energy Z (rest σ t) T / N ≤ C := by
    rw [cut,net] at pos
    linarith only [pos,div_nonneg u'.ok.energy_nonneg (res_pos N).le,
      (abs_le.mp (gain_bound hf u'.base)).2]
  obtain ⟨V,v,fare,b⟩ := replace_tail a bound size hm (by positivity) hh pays same z cheap
  rw [seam] at b
  obtain ⟨W,w,k⟩ := splice (a.free (a.free u')) v ht rr rr' hf b
  exact ⟨W,w,by linarith only [k,fare,cut,a.net_le u' app N,a.net_le (a.free u') app N]⟩

end
end DiamondDimerizationEntropy.Mesh
