module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridErase.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridEven

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3
noncomputable section

def diamond : Stack := fun _ => true

theorem profile_margin (a : Fin 4 → ℝ) (ha : ∑ i, a i = 1) {δ : ℝ}
    (m : ∀ i, δ ≤ 2*a i ∧ 2*a i + δ ≤ 2) (D : Finset Cell) :
    Margin diamond D 2 2 δ (profile a) := by
  refine ⟨?_, fun e => m e.2⟩
  intro x _
  simp only [profile,← mul_sum,ha]
  norm_num

def CanErase (D : Finset Cell) (l r : Cell) (m : ℕ) (G : Wire → ℝ) : Prop :=
  ∃ Z, Law diamond D 2 Z ∧
    (∀ e ∈ edges diamond D, 0 ≤ Z e ∧ Z e ≤ 2) ∧
    (∀ e : Wire, e.1 ∈ box l r → Z e = 0 ∨ Z e = 2) ∧
    (∀ e : Wire, e.1 ∉ pad l r m → Z e = G e) ∧
    ∀ e ∈ edges diamond D, ∃ z : ℤ, Z e = z

/-- No periodicity of the outer pair is required. Its moving averages
need only be close to the reference in the collar, at one fixed scale. -/
theorem erase (a : Fin 4 → ℝ) (ha : ∑ i, a i = 1) {δ : ℝ} {k : ℕ}
    (m : ∀ i, δ ≤ 2*a i ∧ 2*a i + δ ≤ 2) (hp : 0 < δ)
    (hk : 1944 ≤ k) (wide : 2 ≤ k*δ) :
    ∃ L : ℕ, ∀ d ≥ L, ∃ M : ℕ, ∀ n ≥ M, ∀ (D : Finset Cell) (l r : Cell) (G : Wire → ℝ),
      l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2 →
      pad l r (6*(n+2)) ⊆ D → Width l r (6*(n+2)) (k*n) →
      Feasible diamond D 2 2 G → (∀ e, ∃ z : ℤ, G e = z) →
      Quiet diamond (pad l r (6*(n+2)) \ box l r) d (rate k δ*n^3) (G-profile a) →
      CanErase D l r (6*(n+2)) G := by
  have h : ∀ i, 0 < a i ∧ a i < 1 := by
    intro i
    constructor <;> linarith only [hp,(m i).1,(m i).2]
  have kp : 0 < k := by omega
  have rp := rate_pos k hp
  obtain ⟨F,L,f,even,flat⟩ := even_approx a h ha
    (show 0 < rate k δ / (k:ℝ)^3 by positivity)
  refine ⟨L,fun d hd => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (lossArea k k d 2 / rate k δ)
  refine ⟨M,fun n hn D l r G hl sub w g intG fg => ?_⟩
  have cut : lossArea k k d 2 ≤ rate k δ * n := by
    rw [mul_comm,← div_le_iff₀ rp]
    exact hM.le.trans (by exact_mod_cast hn)
  have ff := flat d hd l r _ _ w
  rw [Nat.cast_mul,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at ff
  have fi (e : Wire) (_ : e.1 ∈ box l r) : ∃ z : ℤ, F e = z := by
    rcases even e with h0|h2
    · exact ⟨0,by simpa using h0⟩
    exact ⟨2,by simpa using h2⟩
  obtain ⟨Z,law,bz,ez,out,iz⟩ := patch_integer diamond D hl sub hk w le_rfl hp
    (by norm_num) wide (f D) g (profile_margin a ha m D) cut ff fg
    ⟨2,by norm_num⟩ ⟨2,by norm_num⟩ fi (fun e _ _ => intG e)
  exact ⟨Z,law,bz,fun e he => (ez e he).symm ▸ even e,out,iz⟩

end

end DiamondDimerizationEntropy.GridIce
