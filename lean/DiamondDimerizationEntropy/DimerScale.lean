module

public import DiamondDimerizationEntropy.DimerOrder
public import DiamondDimerizationEntropy.PlaneScale

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

/-- An additional period of the prescribed trace is inherited by the
solution. The translated solution is admissible with the same energy. -/
theorem Solved.extra (s : Solved f U) (e : ∀ x, f (x+w) = f x+m) : Period w m U := by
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
  intro x z
  have r := congrFun (s.unique v) (x,z)
  simp only [shift] at r
  linarith only [r]

theorem scale_cone (a : Secant U) (h : 0 < w) : Secant (scale w U) := by
  intro p q hp hq
  have b := a (p.1/w,p.2/w) (q.1/w,q.2/w) (div_nonneg hp h.le) (div_nonneg hq h.le)
  have e := mul_le_mul_of_nonneg_left b h.le
  dsimp only at e
  rw [mul_max_of_nonneg _ _ h.le,← sub_div,← sub_div,abs_div,abs_of_pos h,
    mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne',mul_sub] at e
  exact e

def shrink (w : ℝ) (f : ℝ → ℝ) (x : ℝ) := w*f (x/w)

theorem Solved.shrink_period (s : Solved f U) (h : 0 < w) :
    ∀ x, shrink w f (x+w) = shrink w f x+w*(1/4) := by
  intro x
  have l := s.period (x/w) 0
  rw [s.trace,s.trace] at l
  rw [shrink,shrink,add_div,div_self h.ne',l,mul_add]

theorem Solved.scaled (s : Solved f U) (h : 0 < w) :
    Period w (w*(1/4)) (scale w U) ∧ FiniteCost F (cell w) (scale w U) ∧
    ∀ x z, z ≤ 0 → scale w U (x,z) = shrink w f x := by
  have l := s.period.scale h
  have i := (finite_scale h F U 1).mpr s.finite
  rw [mul_one] at l i
  refine ⟨l,i,fun x z hz => ?_⟩
  simp only [scale,shrink,s.bottom _ _ (div_nonpos_of_nonpos_of_nonneg hz h.le)]

theorem Solved.blowup_compare (s : Solved f U) (h : 0 < w)
    (l : Lip 2 1 V) (c : Secant V) (r : Period w (w*(1/4)) V)
    (i : FiniteCost F (cell w) V) (d : Fixed (shrink w f) V) :
    energy F (cell w) (scale w U) ≤ energy F (cell w) V := by
  have hi := inv_pos.mpr h
  have p := r.scale hi
  have fi := (finite_scale hi F V w).mpr i
  rw [inv_mul_cancel₀ h.ne',inv_mul_cancel_left₀ h.ne'] at p
  rw [inv_mul_cancel₀ h.ne'] at fi
  have t : Fixed f (scale w⁻¹ V) := by
    intro x
    simp only [scale,zero_mul,d _,shrink,div_inv_eq_mul,mul_div_cancel_right₀ _ h.ne',
      inv_mul_cancel_left₀ h.ne']
  have a := s.optimal _ ⟨l.scale hi,scale_cone c hi,p,t,fi⟩
  have k := energy_scale hi F V w
  rw [inv_mul_cancel₀ h.ne'] at k
  rw [k,inv_pow,← div_eq_inv_mul] at a
  have j := energy_scale h F U 1
  rw [mul_one] at j
  rw [j,mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < w^2)).mp a

end
end DiamondDimerizationEntropy.DimerPlane
