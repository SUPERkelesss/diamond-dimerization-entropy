module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GridPatch.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GridQuiet

@[expose] public section
namespace DiamondDimerizationEntropy.GridIce
open Finset Grid3 FlowHall
noncomputable section
variable (σ : Stack) (D : Finset Cell)

variable {l r : Cell} {n N k d : ℕ} {H F G : Wire → ℝ} {c t δ : ℝ}

def Feasible (c t : ℝ) (F : Wire → ℝ) : Prop :=
  Law σ D t F ∧ ∀ e, 0 ≤ F e ∧ F e ≤ c

def Margin (c t δ : ℝ) (H : Wire → ℝ) : Prop :=
  Law σ D t H ∧ ∀ e, δ ≤ H e ∧ H e + δ ≤ c

def rate (k : ℕ) (δ : ℝ) : ℝ := δ / (64*(factor k + 1))

theorem rate_pos (k : ℕ) (hp : 0 < δ) : 0 < rate k δ := by
  unfold rate factor
  positivity

theorem patch_size (hp : 0 < δ) (hc : 0 ≤ c) (rN : N ≤ k*n)
    (cut : lossArea k k d c ≤ rate k δ * n) :
    32*(rate k δ*n^3+lossArea N k d c)*factor k ≤ δ*((n:ℝ)+2)*((n:ℝ)+1)^2 := by
  have fn : 0 ≤ factor k := by unfold factor; positivity
  have rp := rate_pos k hp
  have u : lossArea N k d c ≤ rate k δ*n^3 := by
    calc
      _ ≤ lossArea (k*n) k d c := by
        unfold lossArea
        gcongr
      _ = lossArea k k d c * n^2 := by simp only [lossArea,Nat.cast_mul]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right cut (sq_nonneg (n:ℝ))]
  calc
    _ ≤ 32*(rate k δ*n^3 + rate k δ*n^3)*(factor k+1) := by gcongr; linarith
    _ = δ*n^3 := by
      have u' : 0 < factor k+1 := by positivity
      have a := div_mul_cancel₀ δ (show (64*(factor k+1)) ≠ 0 by positivity)
      unfold rate
      linarith only [congrArg (fun x : ℝ => x*(n:ℝ)^3) a]
    _ ≤ _ := by
      rw [pow_succ,← mul_assoc]
      nlinarith only [show 0 ≤ δ*(n:ℝ)^2 by positivity,show 0 ≤ δ*n by positivity,hp]

theorem restrict_sub (F H : Wire → ℝ) :
    restrictFlow σ D (F-H) = restrictFlow σ D F - restrictFlow σ D H := by
  funext y
  simp only [Pi.sub_apply,restrictFlow]

theorem toTargets (hp : 0 < δ) (hc : 0 ≤ c) (wide : c ≤ k*δ)
    (f : Feasible σ D c t F) (g : Feasible σ D c t G) (a : Margin σ D c t δ H) :
    Targets (tail σ D) (head σ D) (budget D t) (restrictFlow σ D H)
      (restrictFlow σ D F) (restrictFlow σ D G) c δ k :=
  ⟨hp,hc,(law_iff σ D t F).mp f.1,(law_iff σ D t G).mp g.1,(law_iff σ D t H).mp a.1,
    fun e => (f.2 e.val).1,fun e => (f.2 e.val).2,fun e => (g.2 e.val).1,
    fun e => (g.2 e.val).2,fun e => a.2 e.val,wide⟩

theorem patch_integer
    (h : l.1 ≤ r.1 ∧ l.2.1 ≤ r.2.1 ∧ l.2.2 ≤ r.2.2)
    (sub : pad l r (6*(n+2)) ⊆ D) (hk : 1944 ≤ k)
    (side : Width l r (6*(n+2)) N) (rN : N ≤ k*n)
    (hp : 0 < δ) (hc : 0 ≤ c) (wide : c ≤ k*δ)
    (f : Feasible σ D c t F) (g : Feasible σ D c t G) (a : Margin σ D c t δ H)
    (cut : lossArea k k d c ≤ rate k δ * n)
    (ff : Quiet σ (pad l r (6*(n+2)) \ box l r) d (rate k δ * n^3) (F-H))
    (fg : Quiet σ (pad l r (6*(n+2)) \ box l r) d (rate k δ * n^3) (G-H))
    (ht : ∃ z : ℤ, t = z) (ic : ∃ z : ℤ, c = z)
    (fi : ∀ e : Wire, e.1 ∈ box l r → ∃ z : ℤ, F e = z)
    (gi : ∀ e ∈ edges σ D, e.1 ∉ pad l r (6*(n+2)) → ∃ z : ℤ, G e = z) :
    ∃ Z, Law σ D t Z ∧ (∀ e ∈ edges σ D, 0 ≤ Z e ∧ Z e ≤ c) ∧
      (∀ e : Wire, e.1 ∈ box l r → Z e = F e) ∧
      (∀ e : Wire, e.1 ∉ pad l r (6*(n+2)) → Z e = G e) ∧
      ∀ e ∈ edges σ D, ∃ z : ℤ, Z e = z := by
  have p := toTargets σ D hp hc wide f g a
  have b (Y : Wire → ℝ) (v : Feasible σ D c t Y) (e : Wire) : |(Y-H) e| ≤ c := by
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith only [(v.2 e).1,(v.2 e).2,(a.2 e).1,(a.2 e).2,hp]
  have rp := rate_pos k hp
  have bf := quiet_flat σ D sub side hp hc wide (b F f) ff
  have bg := quiet_flat σ D sub side hp hc wide (b G g) fg
  rw [restrict_sub] at bf bg
  exact splice_integer σ D (H := H) (F := F) (G := G) (t := t) (B := rate k δ*n^3+lossArea N k d c) h sub hk side p (by unfold lossArea; positivity)
    (patch_size hp hc rN cut)
    bf bg ht ic fi gi
end

end DiamondDimerizationEntropy.GridIce
