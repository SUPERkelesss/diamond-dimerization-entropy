module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairCarve.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairNoise
public import DiamondDimerizationEntropy.GridCore
public import DiamondDimerizationEntropy.PairErase
public import DiamondDimerizationEntropy.PairExterior
public import DiamondDimerizationEntropy.PairWall
public import DiamondDimerizationEntropy.GridTotal

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce
noncomputable section
variable {a : Tilt} {δ : ℝ} {k j R m L n : ℕ}

def depth (j : ℕ) := 6*(j+2)+1

def Ready (a : Tilt) (δ : ℝ) (k m j : ℕ) :=
  ∀ R : ℕ, depth j ≤ R → 2*R+1 ≤ k*j → ∀ (D : Finset Cell) (o : Cell)
    (q : Double), cube o (2*R) ⊆ D → Balanced diamond D q →
    mass m a q R o ≤ rate k δ * j^3 →
    ∃ w, Balanced diamond D w ∧
      (∀ x ∈ plane (lower o (depth j)) (R-depth j), w (x,3) ≠ 1) ∧
      (∀ e : Wire, e.1 ∉ cube o (2*R) → q e = w e) ∧
      (∀ e : Wire, o.2.2 ≤ e.1.2.2 → q e = w e)

theorem ready (ha : ∑ i, a i = 1) (b : ∀ i, δ ≤ 2*a i ∧ 2*a i + δ ≤ 2) (hp : 0 < δ)
    (hk : 1944 ≤ k) (wide : 2 ≤ k*δ) :
    ∃ L : ℕ, ∀ m ≥ L, ∃ M : ℕ, ∀ j ≥ M, Ready a δ k m j := by
  obtain ⟨l,h⟩ := erase a ha b hp hk wide
  refine ⟨l,fun m hm => ?_⟩
  obtain ⟨J,f⟩ := h m hm
  refine ⟨J,fun j hj R hr w D o q sub bal flat => ?_⟩
  let u := loCore o R (depth j)
  let v := hiCore o R (depth j)
  have hl : u.1 ≤ v.1 ∧ u.2.1 ≤ v.2.1 ∧ u.2.2 ≤ v.2.2 := by
    simp only [u,v,loCore,hiCore]
    omega
  have inc : pad u v (6*(j+2)) ⊆ cube o (2*R) :=
    fun _ hx => (core_pad o R _ hr hx).1
  have g := f j hj D u v (load q) hl (inc.trans sub)
    (core_width o R _ _ hr w) (level_feasible D bal) (level_integer q)
    (quiet_noise (sdiff_subset.trans inc) flat)
  obtain ⟨z,bz,off,out⟩ := erased D u v _ q bal g (inc.trans sub)
  refine ⟨z,bz,fun x hx => off (x,3) ?_,fun e he => (out e (fun t => he (inc t))).symm,
    fun e he => (out e (fun t => (core_pad o R _ hr t).2.not_ge he)).symm⟩
  exact (box_core o R (depth j)).symm ▸ hx

abbrev Chain (D : Finset Cell) := Twins diamond D
theorem routes (D : Finset Cell) (z : Chain D) : Routing diamond D z.val.level z.val.d := z.property.routing diamond D

def toll (R H n : ℕ) : ℝ :=
  (2*(R:ℝ)+1)^2*H*(8/(n:ℝ)) + 8*(2*(R:ℝ)+1)*H

theorem carve (f : Ready a δ k m j) (hr : depth j ≤ R) (w : 2*R+1 ≤ k*j)
    (hn : 0 < n) (D : Finset Cell) (o : Cell) (sub : cube o (2*R) ⊆ D) (z : Chain D)
    (flat : mass m a z.val.level R o ≤ rate k δ * j^3) :
    ∃ u : Chain D, SameFar o (2*R+2) z.val u.val ∧ Retained diamond D o (2*R+2) z.val u.val ∧
      Outside D (routes D z) (routes D u) o.2.2 ∧
      |planeTotal (fun x => flux diamond D (routes D u) n (x,3)) R o| ≤
        toll R (depth j) n := by
  obtain ⟨p,b,off,eq,hi⟩ := f R hr w D o _ sub (z.property.balanced _ _) flat
  obtain ⟨u,g,rfl',s,t,h⟩ := replace diamond D z.property b eq
  subst p
  exact ⟨⟨u,g⟩,s,t,outside D _ _ hi h,wall D _ o hn hr
    ((slab_cube o _ _ hr).trans sub) off⟩
end

end DiamondDimerizationEntropy.PairGraph
