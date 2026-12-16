module

public import DiamondDimerizationEntropy.SlowResolution

/-! Simultaneous localization for all prescribed odd reciprocal
depths. The signed background mean can be made arbitrarily small.
The same geometry, mean and force work for every tame penalty. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open Prism (width)
open scoped BigOperators
noncomputable section

variable {L N T d m l k t : ℕ} [NeZero L] [NeZero N]
  {U : Flow (Space L N)} {σ : ℕ → Bool}
  {κ η δ ζ a g D : ℝ}

open ThermodynamicLimit
variable {n h j : ℕ} {C : ℝ}

structure Grid (s : Settings n δ) (L h d N : ℕ) [NeZero L] [NeZero N]
    (C : ℝ) : Prop where
  tall : s.H ≤ h
  high : L ≤ h
  fine : n ≤ N
  batch : Batch n d N
  trace : Rules N (X L N) (Y L N) (h*N) (traceCap L 0 s.g s.ζ) s.η
  patch : Switches N (X L N) (Y L N) (h*N) C s.η
  fast : Fast.CanSeal N s.H s.g n (s.g^2)

theorem select_grid (he : sIh ≤ sIc) (s : Settings n δ) (o : Odd L)
    (hc : 0 ≤ C) : ∃ h d N : ℕ, ∃ _ : NeZero N, Grid s L h d N C := by
  have v : 0 ≤ traceCap L 0 s.g s.ζ := by
    have := size_nonneg L 0 s.g
    have := s.z
    unfold traceCap
    positivity
  obtain ⟨h,⟨hh,hl⟩,a,b⟩ := (((eventually_ge_atTop s.H).and (eventually_ge_atTop L)).and
    ((rules he o v s.y).and (switch_surface he o hc s.y))).exists
  obtain ⟨d,r,t⟩ := (a.and b).exists
  obtain ⟨J,j,f⟩ := resolutions n d
  obtain ⟨i,⟨p,u⟩,x,y⟩ := (j.eventually (((eventually_ge_atTop n).and s.cap).and
    (r.and t))).exists
  obtain ⟨odd,dv,z⟩ := f i
  let : NeZero (J i) := ⟨odd.pos.ne'⟩
  exact ⟨h,d,J i,inferInstance,hh,hl,p,z,x odd dv,y odd dv,u⟩

structure Stage (n H N : ℕ) [NeZero N] (a g b : ℝ) : Prop where
  fine : n ≤ N
  tall : n ≤ H
  odd : ∀ i : ℕ, Odd i → i ≤ n → i ∣ N
  force : 0 < g
  small : g ≤ a
  bound : |b| ≤ a
  room : ∃ r, Interior b g r
  test : ∀ i : ℕ, Odd i → i ≤ n → ∀ q : Penalty (ZMod N), Tame q n →
    ∃ Z, Fast.Witness q H (N/i) b g Z

theorem stage (he : sIh ≤ sIc) (n : ℕ) (ha : 0 < a) (ba : a ≤ 1/32) :
    ∃ H N : ℕ, ∃ _ : NeZero N, ∃ g b, Stage n H N a g b := by
  obtain ⟨j,jo,ε,ep,small⟩ := trace_scale ha
  let δ := min ε a
  have dp : 0 < δ := lt_min ep ha
  have de : δ ≤ ε := min_le_left _ _
  have da : δ ≤ a := min_le_right _ _
  obtain ⟨s⟩ := settings n dp (da.trans ba)
  obtain ⟨A,nz,o,dv,js,z⟩ := period_length s jo
  let : NeZero A := nz
  obtain ⟨h,d,N,nn,e⟩ := select_grid he s o (abs_nonneg (capacity A 0 s.g s.α n))
  let : NeZero N := nn
  obtain ⟨U,u⟩ := exists_reference (A^11) N (A^9) (h*N) d
    (DiamondDimerizationEntropy.Blocks.axis true) 0 s.g s.ζ s.z.le
  have p := pow_pos (NeZero.pos A) 9
  have v := u.vary (z := s.z) e.trace p s.tiny s.radius.strict.le z.wash
  have l := small u p s.force.le (s.le.trans de) (s.bound.trans de) (s.radius.le.trans de)
    v js (Nat.mul_le_mul_right N e.high)
  obtain ⟨b,y,w,m,t,x,k⟩ := z.pick s.radius (U.b 0) dv (by linarith) ha (by linarith) l v
  have inside : Interior b s.g δ := ⟨by linarith,dp,by linarith,s.rho b (by linarith)⟩
  refine ⟨s.H,N,nn,s.g,b,e.fine,s.tall,e.batch.odd_div,s.force,s.le.trans da,
    y,⟨δ,inside⟩,?_⟩
  intro i oi hi q f
  exact Fast.localized s.plan m u e.patch (le_abs_self _) (Nat.mul_le_mul_right N e.tall)
    inside k t f (by rw [x]; exact s.payment) s.force e.fast s.slack s.tight
    (Nat.div_le_self _ _) s.high (e.batch.depth i oi hi)

end
end DiamondDimerizationEntropy.Slow
