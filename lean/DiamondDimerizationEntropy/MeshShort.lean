module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshShort.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshHeight

/-! Compress a sealed trial and create a strict margin with an
explicit loss. This works for every trial after convolution. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G} {σ : ℕ → Bool}
  {U : Flow G} {T d : ℕ} {g : G → ℝ} {c r M η : ℝ}

namespace Sealed

theorem shrink (a : Sealed x y c σ T U) (s : U.Smooth x y T η)
    (bg : ∀ p, |g p| ≤ M) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ V : Flow G, Sealed x y c σ T V ∧ V.Smooth x y T η ∧ V.Margin σ T (r/4) ∧
      U.value σ T g ≤ V.value σ T g + r*M := by
  have m := a.ok.scale hr' hr.le
  refine ⟨U.scale (1-r),⟨⟨a.div.scale _,m.admits (by positivity),
    scale_base a.base hr.le hr'⟩,fun p => by simp [Flow.scale,a.top]⟩,
    s.scale (abs_le.mpr ⟨by linarith,by linarith⟩),m,?_⟩
  rw [value_eq,value_eq]
  linarith only [gain_scale bg a.base hr.le,a.ok.energy_scale hr.le hr']

theorem compress (a : Sealed x y 1 (stretch d σ) (T*width d) U)
    (s : U.Smooth x y (T*width d) η) (bg : ∀ p, |g p| ≤ M)
    (hr : 0 < r) (hr' : r ≤ 1) (small : 4*width d*η ≤ r/4) :
    ∃ V : Flow G, Sealed x y (width d) σ T V ∧ V.Smooth x y T η ∧
      U.value (stretch d σ) (T*width d) (magnify d g) ≤
        width d*(V.value σ T g + r*(M+T*bulkP 0)) := by
  let W := U.compress d
  let v := groupMarks d (U.row (stretch d σ))
  have hv (t) (ht : t < T) (p) : v t p ∈ domain :=
    mean_mem (strip_ne d t) (fun k hk => a.ok _ (strip_lt ht hk) _)
  obtain ⟨adm,le⟩ := recover_energy (U := W) (σ := σ) hv hr hr'
    (fun _ ht p j => (s.approx_group (σ := σ) a.div ht p j).trans small)
  have b : W.b 0 = U.b 0 := by simp [W,Flow.compress]
  have e (p) : |W.b 0 p| ≤ 1 := by rw [b]; exact a.base p
  refine ⟨W.scale (1-r),⟨⟨a.div.compress.scale _,adm,scale_base e hr.le hr'⟩,
    fun p => by change (1-r)*U.b (T*width d) p = 0; rw [a.top,mul_zero]⟩,
    s.compress.scale (abs_le.mpr ⟨by linarith,by linarith⟩),?_⟩
  have z := gain_scale bg e hr.le
  rw [show gain W g = gain U g by rw [gain,gain,b]] at z
  rw [value_eq,value_eq,gain_magnify]
  have w : 0 ≤ (width d:ℝ) := by positivity
  have p : (width d:ℝ)*(∑ t ∈ range T, 𝔼 z, charge (v t z)) ≤
      energy U (stretch d σ) (T*width d) := group_energy a.ok
  linarith only [p,mul_le_mul_of_nonneg_left le w,mul_le_mul_of_nonneg_left z w]

end Sealed

theorem magnify_approx {K : G → ℝ} {δ : ℝ} (a : Approx K g δ) (d : ℕ) :
    Approx K (magnify d g) (width d*δ) := by
  intro p
  simp only [magnify,mul_assoc,← mul_expect,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (width d))]
  exact mul_le_mul_of_nonneg_left (a p) (by positivity)

theorem compress_lower {K : G → ℝ} {δ : ℝ}
    (a : Sealed x y 1 (stretch d σ) (T*width d) U)
    (ker : Kernel x y η K) (app : Approx K g δ) (bg : ∀ p, |g p| ≤ M)
    (hr : 0 < r) (hr' : r ≤ 1) (small : 4*width d*η ≤ r/4) :
    ∃ V : Flow G, Sealed x y (width d) σ T V ∧ V.Smooth x y T η ∧ V.Margin σ T (r/4) ∧
      U.value (stretch d σ) (T*width d) (magnify d g) ≤
        width d*(V.value σ T g + r*(2*M+T*bulkP 0) + δ) := by
  have l := ker.value_le a.toFree (magnify_approx app d)
  obtain ⟨W,w,s,h⟩ := (ker.sealed a).compress (ker.regular a.ok) bg hr hr' small
  obtain ⟨V,v,q,m,e⟩ := w.shrink s bg hr hr'
  refine ⟨V,v,q,m,?_⟩
  linarith only [l,h,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (width d) (α := ℝ))]

end
end DiamondDimerizationEntropy.Mesh
