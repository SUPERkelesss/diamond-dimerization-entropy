module

public import DiamondDimerizationEntropy.DimerScale
public import DiamondDimerizationEntropy.DimerSawtooth

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

open ThermodynamicLimit

/-- Work on the unit cylinder. Existence for the smaller repeated
trace follows from the finite-grid test itself under the tie hypothesis. -/
theorem Solved.repeat_scale (s : Solved f U) (he : sIh ≤ sIc)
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
  obtain ⟨V,v,_⟩ := obtain_solution he c (show Odd 1 from ⟨0,rfl⟩)
  have q := v.extra (s.shrink_period h)
  have j := (q.finite_multiple h material v.lip hn).mp
    (by rw [e]; exact v.finite)
  have le := s.blowup_compare h v.lip v.cone q j v.trace
  have lw := r.energy_multiple h material l hn i
  have lv := q.energy_multiple h material v.lip hn j
  rw [e] at lw lv
  refine ⟨⟨c,fun Y y => le_trans ?_ (v.optimal Y y)⟩,b⟩
  rw [lw,lv]
  exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)

theorem tooth_smaller {n : ℕ} (h : 0 < n) : tooth ≤ shrink (n:ℝ)⁻¹ tooth := by
  intro x
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have a := tooth_scale (x*n) (show 0 < (1:ℕ) by decide) h (one_dvd n)
  rw [Nat.cast_one,one_mul,div_one,mul_div_cancel_right₀ _ hp.ne'] at a
  rw [shrink,div_inv_eq_mul,← div_eq_inv_mul,le_div_iff₀ hp,mul_comm]
  exact a

theorem tooth_step (he : sIh ≤ sIc) (s : Solved tooth U) {n : ℕ} (h : 0 < n)
    (x z : ℝ) : (n:ℝ)*U (x/n,z/n) ≤ U (x,z) := by
  have hp : (0:ℝ) < n := by exact_mod_cast h
  have v := s.repeat_scale he h (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne')
  have a := s.order v (tooth_smaller h) (x/n) (z/n)
  rw [scale,div_inv_eq_mul,div_inv_eq_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne',
    ← div_eq_inv_mul,le_div_iff₀ hp,mul_comm] at a
  exact a

theorem tooth_decreasing (he : sIh ≤ sIc) (s : Solved tooth U) :
    CornerScaling.Decreasing (fun x z => U (x,z)) := by
  intro x z _ m n hm hn d
  obtain ⟨k,rfl⟩ := d
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have a := mul_le_mul_of_nonneg_left (tooth_step he s hk (x/m) (z/m)) (Nat.cast_nonneg m)
  simpa only [CornerScaling.dilation,Nat.cast_mul,mul_assoc,div_div] using a

end
end DiamondDimerizationEntropy.DimerPlane
