module

public import DiamondDimerizationEntropy.HeightOrder
public import DiamondDimerizationEntropy.StripSign
public import DiamondDimerizationEntropy.PlaneComparison
public import DiamondDimerizationEntropy.CornerLimit

/-!
# Inserting a slope-one-half segment

Both heights are minimizers with increment 1/4. The initial trace is
the sawtooth, and the new one is cut by the prescribed line. A bound
on the original height at one depth propagates to the entire rectangle
for the second height.
-/
@[expose] public section
namespace DiamondDimerizationEntropy.Insertion
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner
open Patch StripFlux
noncomputable section

def plane (ρ : ℝ) (v : Pt) := v.1/2 - ρ/24 - 5/12*v.2
def saw (x : ℝ) := min x 0
def modified (ρ x : ℝ) := min (saw x) (x/2-ρ/24)

def Bottom (H : Pt → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (-1/4:ℝ) (3/4), ∀ z ≤ 0, H (x,z) = u x

variable {F H G A : Pt → ℝ} {U V : Pt → Pt} {ρ : ℝ}

lemma bottom_order (ph : Increment H (1/4)) (pg : Increment G (1/4))
    (bh : Bottom H saw) (bg : Bottom G (modified ρ)) :
    ∀ v : Pt, v.2 ≤ 0 → G v ≤ H v := by
  rintro ⟨x,z⟩ hz
  let d := fun s : ℝ => G (s,z)-H (s,z)
  have hp : Function.Periodic d 1 := by
    intro s
    change G (X 1 (s,z)) - H (X 1 (s,z)) = G (s,z)-H (s,z)
    rw [ph,pg]
    ring
  let k := ⌊x+1/4⌋
  have h₁ : (k:ℝ) ≤ x+1/4 := Int.floor_le _
  have h₂ : x+1/4 < (k:ℝ)+1 := Int.lt_floor_add_one _
  have hs : x-k*1 ∈ Icc (-1/4:ℝ) (3/4) := ⟨by linarith,by linarith⟩
  have hd : d (x-k*1) ≤ 0 := by
    unfold d
    rw [bg _ hs _ hz,bh _ hs _ hz]
    exact sub_nonpos.mpr (min_le_left _ _)
  rw [hp.sub_int_mul_eq k] at hd
  exact sub_nonpos.mp hd

lemma plane_admissible (ρ : ℝ) (D : Set Pt) :
    Admissible D (plane ρ) (fun _ => (1/2,5/12)) := by
  refine ⟨(show ContDiff ℝ 1 (plane ρ) by unfold plane; fun_prop).locallyLipschitz,
    measurable_const,fun _ => ?_,?_⟩
  · norm_num [triangle]
  · filter_upwards with v
    constructor
    · exact (((hasDerivAt_id' v.1).div_const 2).sub_const (ρ/24)).sub_const (5/12*v.2)
    · exact ((hasDerivAt_id' v.2).const_mul (5/12)).const_sub (v.1/2-ρ/24) |>.congr_deriv
        (by ring)

lemma geometry (hr : 0 < ρ) (hs : ρ ≤ 1) (bg : Bottom G (modified ρ))
    (hb : ∀ x ∈ Icc (-ρ/12) (ρ/12), ∀ z ∈ Icc (0:ℝ) ρ, G (x,z) ≤ plane ρ (x,z)) :
    Inserted G ρ := by
  have h₁ : (-ρ/12) ∈ Icc (-1/4:ℝ) (3/4) := ⟨by linarith,by linarith⟩
  have h₂ : ρ/12 ∈ Icc (-1/4:ℝ) (3/4) := ⟨by linarith,by linarith⟩
  have h₃ : (-1/4:ℝ) ≤ 3/4 := by norm_num
  have eq (x : ℝ) (hx : x ∈ Icc (-ρ/12) (ρ/12)) : G (x,0) = x/2-ρ/24 := by
    rw [bg x ⟨h₁.1.trans hx.1,hx.2.trans h₂.2⟩ 0 le_rfl]
    exact min_eq_right (le_min (by linarith [hx.1]) (by linarith [hx.2]))
  have h₄ : -ρ/12 ≤ ρ/12 := by linarith
  refine ⟨hr,hs,?_,?_,eq,hb⟩
  · rw [eq _ (left_mem_Icc.mpr h₄),bg _ (left_mem_Icc.mpr h₃) _ le_rfl]
    unfold modified saw
    rw [min_eq_left (by norm_num : (-1/4:ℝ) ≤ 0),min_eq_left (by linarith)]
    ring
  · rw [eq _ (right_mem_Icc.mpr h₄),bg _ (right_mem_Icc.mpr h₃) _ le_rfl]
    unfold modified saw
    rw [min_eq_right (by norm_num : (0:ℝ) ≤ 3/4),min_eq_left (by linarith)]
    ring

theorem inserted (d : Density F) (hr : 0 < ρ) (hs : 4*ρ < 1/4)
    (h : Minimizer F H U (1/4)) (bh : Bottom H saw)
    (g : Minimizer F G V (1/4)) (bg : Bottom G (modified ρ))
    (f : Field G V) (opt : Minimum (-4*ρ) (4*ρ) ρ G V F)
    (top : ∀ x, |x| ≤ 4*ρ → H (x,ρ) ≤ x/2-ρ/24-5/12*ρ)
    (sides : ∀ x, |x| ≤ 4*ρ → ∀ z ∈ Icc (0:ℝ) ρ, H (x,z) ≤ min x 0) :
    Inserted G ρ := by
  have adm : Admissible (rect (-4*ρ) (4*ρ) ρ) G V :=
    ⟨f.lip,f.meas,f.mem,f.grad_on⟩
  have bd (v : Pt) (hv : edge (-4*ρ) (4*ρ) ρ v) : G v ≤ plane ρ v := by
    rcases v with ⟨x,z⟩
    obtain ⟨⟨⟨hx,hx'⟩,hz⟩,hcase⟩ := hv
    change -4*ρ ≤ x at hx
    change x ≤ 4*ρ at hx'
    change z ∈ Icc (0:ℝ) ρ at hz
    have hw : |x| ≤ 4*ρ := abs_le.mpr ⟨by linarith,hx'⟩
    have hg := Patch.order (x := x) (z := z) d g h (bottom_order h.period g.period bh bg) ⟨by linarith,by linarith⟩ hz.1
    have low := sides _ hw _ hz
    change G (x,z) ≤ x/2-ρ/24-5/12*z
    change x = -4*ρ ∨ x = 4*ρ ∨ z = 0 ∨ z = ρ at hcase
    rcases hcase with e|e|rfl|rfl
    · linarith [low.trans (min_le_left _ _),hz.2]
    · linarith [low.trans (min_le_right _ _),hz.2]
    · rw [bg x ⟨by linarith,by linarith⟩ 0 le_rfl,mul_zero,sub_zero]
      exact min_le_right _ _
    · exact hg.trans (top _ hw)
  have cmp := Patch.compare (by linarith : -4*ρ < 4*ρ) hr d.cont d.convex d.strict adm opt
    (plane_admissible ρ _) (by norm_num) (by norm_num) bd
  exact geometry hr (by linarith) bg (fun x hx z hz =>
    cmp (x,z) ⟨⟨by change -4*ρ ≤ x; linarith [hx.1],
      by change x ≤ 4*ρ; linarith [hx.2]⟩,hz⟩)

end
end DiamondDimerizationEntropy.Insertion
