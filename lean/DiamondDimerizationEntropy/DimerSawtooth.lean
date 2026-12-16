module

public import DiamondDimerizationEntropy.DimerReflection
public import DiamondDimerizationEntropy.DimerExtension
public import DiamondDimerizationEntropy.SawtoothInsert

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {w m a b t : ℝ}

open SawtoothOrder (bottom bottom_period bottom_formula bottom_increment bottom_symm ordered_bottom)
open Insertion (Bottom modified saw)

private theorem eighth_pos : 0 < (1/8:ℝ) := by norm_num
private theorem u : (1/8:ℝ) < 1/2 := by norm_num

/-- The ice sawtooth uses maximum slope 1/2. Doubling the heights
and starting at mean 1/8 gives the dimer trace. -/
def tooth (x : ℝ) := 2 * bottom (1/8) x

theorem tooth_trace : Trace tooth := by
  constructor
  · intro x
    rw [tooth,tooth,bottom_period eighth_pos u]
    ring
  intro x y h
  obtain ⟨a,b⟩ := bottom_increment eighth_pos u x y h
  unfold tooth
  constructor <;> linarith only [a,b]

private theorem side_eq : Icc (-(1:ℝ)/4) (3/4) = Icc (-2*(1/8)) (1-2*(1/8)) := by
  norm_num

theorem tooth_value (x : ℝ) (h : x ∈ Icc (-1/4:ℝ) (3/4)) : tooth x = saw x := by
  rw [side_eq] at h
  rw [tooth,bottom_formula eighth_pos u h,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_zero,show 2*(x/2) = x by ring]
  rfl

theorem tooth_bottom (s : Solved tooth U) : Bottom U saw :=
  fun x h z hz => (s.bottom x z hz).trans (tooth_value x h)

theorem tooth_reverse (x : ℝ) : tooth (-1/4-x) = -1/4-tooth x := by
  unfold tooth
  rw [show (-1/4:ℝ) = -2*(1/8) by norm_num,bottom_symm eighth_pos u]
  ring

theorem tooth_scale (x : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (d : m ∣ n) :
    (n:ℝ)*tooth (x/n) ≤ m*tooth (x/m) := by
  unfold tooth
  linarith only [ordered_bottom eighth_pos u x hm hn d]

theorem tooth_fixed (s : Solved tooth U) (z : ℝ) :
    U (-1/8,z) = -1/8 ∧ U (3/8,z) = 0 := by
  have a := s.symmetric tooth_reverse (-1/8) z
  have b := s.symmetric tooth_reverse (3/8) z
  have h := s.period (-5/8) z
  rw [show (-1/4:ℝ)- -1/8 = -1/8 by norm_num] at a
  rw [show (-1/4:ℝ)-3/8 = -5/8 by norm_num] at b
  rw [show (-5/8:ℝ)+1 = 3/8 by norm_num] at h
  constructor <;> linarith only [a,b,h]

theorem tooth_boundary (s : Solved tooth U) :
    CornerScaling.LocalCorner (fun x z => U (x,z)) := by
  refine ⟨1/8,eighth_pos,?_⟩
  intro x hx
  obtain ⟨l,r⟩ := abs_lt.mp hx
  have e := tooth_bottom s x ⟨by linarith,by linarith⟩ 0 le_rfl
  refine ⟨e,fun z hz _ => ?_⟩
  obtain ⟨a,b⟩ := tooth_fixed s z
  have h := (s.cone.horizontal z hz (-1/8) x (by linarith)).2
  have k := (s.cone.horizontal z hz x (3/8) (by linarith)).1
  constructor
  · linarith only [(abs_le.mp (s.flux.vert x z hz)).1]
  change U (x,z) ≤ U (x,0)
  rw [e,saw]
  exact le_min (by linarith only [h,a]) (by linarith only [k,b])

theorem modified_trace {ρ : ℝ} (h : 0 < ρ) (r : 4*ρ < 1/8) :
    ∃ g, Trace g ∧ ∀ x ∈ Icc (-1/4:ℝ) (3/4), g x = modified ρ x := by
  obtain ⟨a,b,_,c,d⟩ := SawtoothOrder.exists_insert eighth_pos u h (lt_min r (by linarith))
  refine ⟨fun x => 2*a x,⟨?_,?_⟩,?_⟩
  · intro x
    rw [b]; ring
  · intro x y hxy
    obtain ⟨l,r⟩ := c x y hxy
    constructor <;> linarith only [l,r]
  intro x hx
  rw [side_eq] at hx
  change 2*a x = _
  rw [d x hx,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_zero,show 2*(x/2) = x by ring,
    show 2*SawtoothOrder.plane ρ x 0 = x/2-ρ/24 by unfold SawtoothOrder.plane; ring]
  rfl

end
end DiamondDimerizationEntropy.DimerPlane
