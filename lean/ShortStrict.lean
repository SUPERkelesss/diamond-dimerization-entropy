import ShortLeast
import ShortCurrent
import DiamondDimerizationEntropy.Main

/-!
A second proof of the diamond matching theorem.

The scaling, reflection and insertion calculations are adapted from
DimerScale, DimerDilation, DimerReflection, DimerSawtooth, InsertedBottom,
DimerObservation and StrictEntropy. Here the order comes from a least
minimizer. For the strip observation we identify only the lifted current.
-/
namespace DiamondDimerizationEntropy.Insertion
open Set Filter Topology MeasureTheory SlabIntegral Cylinder AngularCorner
open Patch StripFlux
noncomputable section
variable {F H G : Pt → ℝ} {V : Pt → Pt} {ρ : ℝ}

theorem inserted_ordered (d : Density F) (hr : 0 < ρ) (hs : 4*ρ < 1/4)
    (le : G ≤ H) (bg : Bottom G (modified ρ))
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
    have hg := le (x,z)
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

namespace DiamondDimerizationEntropy.ShortStrict
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope)
open TriangleHeight DimerPlane ShortLeast ThermodynamicLimit LogCoordinates
open Fast (Candidate material)
open DimerCost (F lift)
open Insertion (saw)
noncomputable section

variable {U V : P → ℝ} {f : ℝ → ℝ} {w m : ℝ}

/-- Translation by any period sends the least solution to a solution. -/
private theorem shift_le (ls : IsLeast (solutions f) U) (e : ∀ x, f (x+w) = f x+m) :
    ∀ x z, U (x,z) ≤ U (x+w,z) + -m := by
  have s : Solved f U := ls.1
  have l := s.lip.shift w (-m)
  have h := s.period.shift w (-m)
  have i := (s.period.finite_translate zero_lt_one material s.lip w (-m)).mpr s.finite
  have b (x z : ℝ) (hz : z ≤ 0) : shift w (-m) U (x,z) = f x := by
    simp only [shift,s.bottom _ _ hz,e x,add_neg_cancel_right]
  have c : Secant (shift w (-m) U) := by
    intro x y hx hy
    have a := s.cone (x.1+w,x.2) (y.1+w,y.2) hx hy
    simp only [add_sub_add_right_eq_sub] at a
    simpa only [shift,add_sub_add_right_eq_sub] using a
  have v : Solved f (shift w (-m) U) :=
    ⟨⟨⟨l,c,h,fun x => b x _ le_rfl,i⟩,
      fun _ a => (s.period.energy_translate zero_lt_one material s.lip w (-m)).trans_le
        (s.optimal _ a)⟩,b⟩
  exact fun x z => ls.2 v (x,z)

private theorem extra (ls : IsLeast (solutions f) U) (e : ∀ x, f (x+w) = f x+m) :
    Period w m U := by
  have back (x : ℝ) : f (x + -w) = f x + -m := by
    have a := e (x-w)
    rw [sub_add_cancel] at a
    rw [← sub_eq_add_neg]
    linarith only [a]
  intro x z
  have a := shift_le ls e x z
  have b := shift_le ls back (x+w) z
  rw [add_neg_cancel_right,neg_neg] at b
  linarith only [a,b]

theorem repeat_scale (s : Solved f U) (he : sIh ≤ sIc)
    {n : ℕ} (hn : 0 < n) (h : 0 < w) (e : (n:ℝ)*w = 1) :
    Solved (shrink w f) (scale w U) := by
  obtain ⟨r,i,b⟩ := s.scaled h
  have l := s.lip.scale h
  have p := r.multiple n
  rw [← mul_assoc,e,one_mul] at p
  have fi := (r.finite_multiple h material l hn).mpr i
  rw [e] at fi
  have c : Candidate (shrink w f) (scale w U) :=
    ⟨l,scale_cone s.cone h,p,fun x => b x 0 le_rfl,fi⟩
  obtain ⟨V,ls⟩ := exists_least he c
  have v : Solved (shrink w f) V := ls.1
  have q := extra ls (s.shrink_period h)
  have j := (q.finite_multiple h material v.lip hn).mp
    (by rw [e]; exact v.finite)
  have le := s.blowup_compare h v.lip v.cone q j v.trace
  have lw := r.energy_multiple h material l hn i
  have lv := q.energy_multiple h material v.lip hn j
  rw [e] at lw lv
  refine ⟨⟨c,fun Y y => le_trans ?_ (v.optimal Y y)⟩,b⟩
  rw [lw,lv]
  exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)

theorem step (he : sIh ≤ sIc) (ls : IsLeast (solutions tooth) U) {n : ℕ} (h : 0 < n)
    (x z : ℝ) : (n:ℝ)*U (x/n,z/n) ≤ U (x,z) := by
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have v := repeat_scale (show Solved tooth U from ls.1) he h (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne')
  have a := below ls v (tooth_smaller h) (x/n,z/n)
  rw [scale,div_inv_eq_mul,div_inv_eq_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne',
    ← div_eq_inv_mul,le_div_iff₀ hp,mul_comm] at a
  exact a

theorem decreasing (he : sIh ≤ sIc) (ls : IsLeast (solutions tooth) U) :
    CornerScaling.Decreasing (fun x z => U (x,z)) := by
  intro x z _ m n hm hn d
  obtain ⟨k,rfl⟩ := d
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have a := mul_le_mul_of_nonneg_left (step he ls hk (x/m) (z/m)) (Nat.cast_nonneg m)
  simpa only [CornerScaling.dilation,Nat.cast_mul,mul_assoc,div_div] using a

private theorem mirror_le (ls : IsLeast (solutions tooth) U) : U ≤ mirror U := by
  have s : Solved tooth U := ls.1
  have b := tooth_reverse
  have p := reflected_period s.period
  have l := s.lip.xflip 0
  have h := reflected_energy s.period s.lip
  have fi : FiniteCost F (cell 1) (mirror U) :=
    (p.finite_translate zero_lt_one material l _ _).mpr (h.1.mpr s.finite)
  have en : energy F (cell 1) (mirror U) = energy F (cell 1) U :=
    (p.energy_translate zero_lt_one material l _ _).trans h.2
  have bd (x z : ℝ) (hz : z ≤ 0) : mirror U (x,z) = tooth x := by
    rw [mirror_formula,s.bottom _ _ hz,b]; ring
  have c : Secant (mirror U) := by
    intro x y hx hy
    have r := reflected_cone s.cone (x.1+1/4,x.2) (y.1+1/4,y.2) hx hy
    simp only [add_sub_add_right_eq_sub] at r
    simpa only [mirror,shift,add_sub_add_right_eq_sub] using r
  have v : Solved tooth (mirror U) :=
    ⟨⟨⟨l.shift _ _,c,p.shift _ _,fun x => bd x _ le_rfl,fi⟩,
      fun Y y => en.trans_le (s.optimal Y y)⟩,bd⟩
  exact ls.2 v

/-- Only upper bounds are needed on the two vertical lines. -/
private theorem upper (ls : IsLeast (solutions tooth) U) (z : ℝ) :
    U (-1/8,z) ≤ -1/8 ∧ U (3/8,z) ≤ 0 := by
  have s : Solved tooth U := ls.1
  have a := mirror_le ls (-1/8,z)
  have b := mirror_le ls (3/8,z)
  rw [mirror_formula] at a b
  have h := s.period (-5/8) z
  rw [show (-1/4:ℝ)- -1/8 = -1/8 by norm_num] at a
  rw [show (-1/4:ℝ)-3/8 = -5/8 by norm_num] at b
  rw [show (-5/8:ℝ)+1 = 3/8 by norm_num] at h
  constructor <;> linarith only [a,b,h]

theorem boundary (ls : IsLeast (solutions tooth) U) :
    CornerScaling.LocalCorner (fun x z => U (x,z)) := by
  have s : Solved tooth U := ls.1
  refine ⟨1/8,by norm_num,?_⟩
  intro x hx
  obtain ⟨l,r⟩ := abs_lt.mp hx
  have e := tooth_bottom s x ⟨by linarith,by linarith⟩ 0 le_rfl
  refine ⟨e,fun z hz _ => ?_⟩
  obtain ⟨a,b⟩ := upper ls z
  have h := (s.cone.horizontal z hz (-1/8) x (by linarith)).2
  have k := (s.cone.horizontal z hz x (3/8) (by linarith)).1
  constructor
  · linarith only [(abs_le.mp (s.flux.vert x z hz)).1]
  change U (x,z) ≤ U (x,0)
  rw [e,saw]
  exact le_min (by linarith only [h,a]) (by linarith only [k,b])

theorem excludes_insertion (s : Solved f U) (he : sIh ≤ sIc) {ρ : ℝ}
    (h : StripFlux.Inserted U ρ) : False := by
  have hp := h.pos
  obtain ⟨K,k,l⟩ := StripFlux.estimate lift s.flux h
    (show 0 < ρ/144 by positivity)
  obtain ⟨i,o,t,z⟩ := small_odd (show 0 < min ρ ((ρ/288)/(4+2*K)) by positivity)
  have a := (le_div_iff₀ (by positivity : 0 < 4+2*K)).mp (le_min_iff.mp z).2
  have b := l _ ⟨t.le,(le_min_iff.mp z).1⟩
  linarith only [b,ShortCurrent.nonpositive s he o,mul_le_mul_of_nonneg_right a t.le,mul_pos hp t]

theorem corner_data (he : sIh ≤ sIc) (ls : IsLeast (solutions tooth) U) :
    CornerLimit.Data (fun x z => U (x,z)) F := by
  have s : Solved tooth U := ls.1
  obtain ⟨r,hr,h⟩ := s.near
  refine ⟨s.cone.horizontal,s.cone.vertical,s.cone.cone,decreasing he ls,
    boundary ls,slope U ∘ toPlane,r,hr,PhysicalPatch.admissible s.loc s.range,?_⟩
  intro K hc hb
  refine PhysicalPatch.transfer s.loc (h _ (hc.image toPlane_lip.continuous) ?_ hb) hc
  rintro _ ⟨p,_,rfl⟩
  exact toPlane_mem p

/-- For a sufficiently small modification the comparison rectangle
forces positive current, contradicting the odd-depth probes. -/
theorem impossible (he : sIh ≤ sIc) : False := by
  obtain ⟨W,w⟩ := tooth_trace.extension_exists
  obtain ⟨U,ls⟩ := exists_least he w
  have s : Solved tooth U := ls.1
  have dat := corner_data he ls
  obtain ⟨r,hr,hc⟩ := dat.boundary
  obtain ⟨ρ,hρ,hsmall,top⟩ := CornerLimit.small_barrier dat Prism.bulk_nonneg DimerCost.cost
    DimerCost.curvature.offSides (show 0 < min r (1/8) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have sides (x : ℝ) (hx : |x| ≤ 4*ρ) (z : ℝ) (hz : z ∈ Icc (0:ℝ) ρ) :
      U (x,z) ≤ min x 0 := by
    obtain ⟨e,b⟩ := hc x (hx.trans_lt h₁)
    exact (b z hz.1 (by linarith [hz.2])).2.trans_eq e
  obtain ⟨g,t,b⟩ := modified_trace hρ h₂
  obtain ⟨Y,y⟩ := t.extension_exists
  obtain ⟨V,lv⟩ := exists_least he y
  have v : Solved g V := lv.1
  have bd : Insertion.Bottom V (Insertion.modified ρ) :=
    fun x hx z hz => (v.bottom x z hz).trans (b x hx)
  have cmp : V ≤ U := by
    apply below lv s
    intro x
    have a := Insertion.bottom_order s.minimizer.period v.minimizer.period
      (tooth_bottom s) bd (x,0) le_rfl
    exact (v.trace x).symm.trans_le (a.trans_eq (s.trace x))
  have h := Insertion.inserted_ordered DimerCost.density hρ (by linarith only [h₂])
    cmp bd v.flux
    (v.rectangle (by linarith only [h₂]) (by linarith only [h₂]) ρ) top sides
  exact excludes_insertion v he h

theorem strict : sIc < sIh := lt_of_not_ge impossible

open Diamond (hexagonal cubic atoms)
open PhysicalBoxes TorusGeometry ClosedIce Layers BoxRates

theorem strict_matching_entropy :
    ∃ s_h s_c : ℝ, s_h > s_c ∧ ∀ A B H : ℕ → ℕ,
      Tendsto A atTop atTop → Tendsto B atTop atTop → Tendsto H atTop atTop →
      Tendsto (fun n => Real.log (D (hexagonal (A n) (B n) (H n))) /
        (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 s_h) ∧
      Tendsto (fun n => Real.log (D (cubic (A n) (B n) (H n))) /
        (atoms (A n) (B n) (H n) : ℝ)) atTop (𝓝 s_c) :=
  ⟨sIh,sIc,strict,fun _ _ _ => Diamond.joint_limits⟩

#print axioms strict_matching_entropy
end
end DiamondDimerizationEntropy.ShortStrict
