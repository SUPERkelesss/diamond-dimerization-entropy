module

public import DiamondDimerizationEntropy.SlowTraceBound

/-! With no macroscopic step in the potential, a vanishing force
forces the coarse normal profile to vanish in mean. The translation
estimate and the small energy estimate are used at different lengths. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Slow
open Finset Mesh Filter Topology Localize
open Prism (width)
open scoped BigOperators
noncomputable section

variable {L N T d m l k t : ℕ} [NeZero L] [NeZero N]
  {U : Flow (Space L N)} {σ : ℕ → Bool}
  {κ η δ ζ a g D : ℝ}

theorem reference.energy {hz : 0 ≤ ζ} (u : reference L N l T d σ 0 g ζ hz U)
    (hl : 0 < l) (hg : 0 ≤ g) :
    Mesh.energy U (stretch d σ) T ≤ N*(L*(g+ζ)) := by
  have x : ∀ p : Space L N, |data L N l 0 g p| ≤ L*g :=
    fun p => by simpa [data,vertical,abs_of_nonneg hg] using signal_bound (L := L) (N := N) hl 0 g p.2
  have a := (abs_le.mp (gain_bound x u.1.base)).2
  have b := (price_nn N (X L N) (Y L N) (stretch d σ) T (data L N l 0 g)).trans u.bound
  have y : ζ ≤ (L:ℝ)*ζ := le_mul_of_one_le_left hz
    (by exact_mod_cast NeZero.one_le (n := L))
  unfold net at b
  rw [mul_comm (N:ℝ),← div_le_iff₀ (res_pos N)]
  linarith only [a,b,y]

theorem low_slice (ha : 0 < a) {j : ℕ} (hj : 0 < j) :
    ∃ δ > 0, ∀ {L N l T d : ℕ} [NeZero L] [NeZero N] {U : Flow (Space L N)}
        {σ : ℕ → Bool} {g ζ : ℝ} {hz : 0 ≤ ζ},
      reference L N l T d σ 0 g ζ hz U → 0 < l → 0 ≤ g → g ≤ δ → ζ ≤ δ →
      j*j ∣ L → L*N ≤ T →
      ∃ t ≤ L/(j*j)*N, (𝔼 p, |U.b t p|) ≤ a := by
  obtain ⟨D,hD,z⟩ := small_energy (half_pos ha)
  let δ := a/(8*D*(j:ℝ)^2)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro L N l T d nL nN U σ g ζ hz u hl hg gs zs dv tall
  let K := L/(j*j)
  have hK : 0 < K := width_pos dv (Nat.mul_pos hj hj)
  have h : K*N ≤ T := (Nat.mul_le_mul_right N (Nat.div_le_self L (j*j))).trans tall
  have shape : (L:ℝ) = K*((j:ℝ)*j) := by exact_mod_cast (Nat.div_mul_cancel dv).symm
  have b : D*Mesh.energy U (stretch d σ) T ≤ ↑(K*N)*(a/4) := by
    have f := (u.energy hl hg).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add gs zs) (res_pos L).le) (res_pos N).le)
    refine (mul_le_mul_of_nonneg_left f hD.le).trans_eq ?_
    rw [shape,Nat.cast_mul]
    have j' : (0:ℝ) < j := by positivity
    unfold δ
    field_simp
    ring
  by_contra! no
  have q := sum_le_sum (s := range (K*N))
    (fun i hi => (no (i+1) (mem_range.mp hi)).le)
  rw [sum_const,card_range,nsmul_eq_mul] at q
  have r := (u.1.toFree.cut h).ok.energy_controls_mass z
  have y := mul_le_mul_of_nonneg_left (u.1.ok.energy_mono h) hD.le
  have p : (0:ℝ) < ↑(K*N)*a := mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hK (NeZero.pos N))) ha
  linarith only [q,r,y,b,p]

theorem depth_ratio {j : ℕ} (hj : 0 < j) (dv : j*j ∣ L)
    (ht : t ≤ L/(j*j)*N) : (t:ℝ)*(2/↑(L/j*N)) ≤ 2/(j:ℝ) := by
  have h : L/(j*j)*j = L/j := by
    apply Nat.eq_of_mul_eq_mul_right hj
    rw [Nat.mul_assoc,Nat.div_mul_cancel dv,Nat.div_mul_cancel ((Nat.dvd_mul_right j j).trans dv)]
  have p := width_pos dv (Nat.mul_pos hj hj)
  rw [← h]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)).trans_eq ?_
  push_cast
  have := res_pos N
  field_simp

theorem trace_scale (ha : 0 < a) :
    ∃ j : ℕ, Odd j ∧ ∃ ε > 0, ∀ {L N l T d : ℕ} [NeZero L] [NeZero N]
        {U : Flow (Space L N)} {σ : ℕ → Bool} {g ζ κ : ℝ} {hz : 0 ≤ ζ},
      reference L N l T d σ 0 g ζ hz U → 0 < l → 0 ≤ g → g ≤ ε → ζ ≤ ε →
      κ ≤ ε → Vary (profile (U.b 0)) κ → j*j ∣ L → L*N ≤ T →
      (𝔼 i, |profile (U.b 0) i|) ≤ a/2 := by
  let θ := a/544
  have p : 0 < θ := by unfold θ; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(min (θ^2) (a/16)))
  let j := 2*k+1
  have jo : Odd j := ⟨k,rfl⟩
  have jp : (0:ℝ) < j := Nat.cast_pos.mpr jo.pos
  have b : 1/(j:ℝ) ≤ min (θ^2) (a/16) := by
    rw [div_le_iff₀ jp,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (hk.le.trans (Nat.cast_le.mpr (by unfold j; omega : k ≤ j)))
  obtain ⟨r,s⟩ := le_min_iff.mp b
  obtain ⟨δ,y,z⟩ := low_slice (by positivity : 0 < a/4) jo.pos
  refine ⟨j,jo,min δ θ,by positivity,?_⟩
  intro L N l T d nL nN U σ g ζ κ hz u hl hg gs zs k' v dv ht
  obtain ⟨t,tb,tm⟩ := z u hl hg (gs.trans (min_le_left _ _)) (zs.trans (min_le_left _ _)) dv ht
  have m := (Nat.dvd_mul_right j j).trans dv
  have h := trace_read u.1 v (width_pos m jo.pos) (Nat.div_le_self _ _) p
    (k'.trans (min_le_right _ _)) ((ratio m jo.pos).trans_le r)
    (tb.trans ((Nat.mul_le_mul_right N (Nat.div_le_self _ _)).trans ht))
  have q := depth_ratio jo.pos dv tb
  unfold θ at h
  rw [show 2/(j:ℝ) = 2*(1/(j:ℝ)) by ring] at q
  linarith only [h,q,tm,s]

end
end DiamondDimerizationEntropy.Slow
