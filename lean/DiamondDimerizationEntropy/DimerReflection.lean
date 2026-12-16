module

public import DiamondDimerizationEntropy.DimerOrder
public import DiamondDimerizationEntropy.DimerSymmetry

@[expose] public section
namespace DiamondDimerizationEntropy.DimerPlane
open Filter Topology MeasureTheory Set SlabIntegral LogGeometry AngularCorner PlaneClass
open PlaneGradient (slope grad_slope measurable_slope)
open TriangleHeight
open Fast (Candidate Cheapest material observedQ)
open DimerCost (F F_continuous)
noncomputable section

variable {U V W : P → ℝ} {f g : ℝ → ℝ} {p : P} {w m a b t : ℝ}

theorem reflected_period (h : Period 1 m U) : Period 1 m (xflip 0 U) := by
  intro x z
  have l := h (0-(x+1)) z
  rw [show 0-(x+1)+1 = 0-x by ring] at l
  simp only [xflip,l]
  ring

theorem reflected_cone (h : Secant U) : Secant (xflip 0 U) := by
  intro p q hp hq
  have l := h (0-q.1,q.2) (0-p.1,p.2) hq hp
  simp only [xflip,neg_sub_neg]
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm p.2] using l

theorem reflected_energy (h : Period 1 m U) (u : Lip 2 1 U) :
    (FiniteCost F (cell 1) (xflip 0 U) ↔ FiniteCost F (cell 1) U) ∧
    energy F (cell 1) (xflip 0 U) = energy F (cell 1) U := by
  have r := reflected_period h
  have l := u.xflip 0
  have e : (-1/2:ℝ)+1 = 1/2 := by norm_num
  have z : -(1/2:ℝ) = -1/2 := by ring
  constructor
  · rw [← r.finite_shift zero_lt_one material l (-1/2),
      ← h.finite_shift zero_lt_one material u (-1/2),e,← z]
    exact finite_xflip material u (fun p _ => F_even p) _ _
  rw [← r.energy_shift_eq zero_lt_one material l (-1/2),
    ← h.energy_shift_eq zero_lt_one material u (-1/2),e,← z]
  exact energy_xflip material u (fun p _ => F_even p) _ _

def mirror (U : P → ℝ) := shift (1/4) (-1/4) (xflip 0 U)

theorem mirror_formula (U : P → ℝ) (x z : ℝ) :
    mirror U (x,z) = -1/4-U (-1/4-x,z) := by
  simp only [mirror,shift,xflip]
  rw [show 0-(x+1/4) = -1/4-x by ring]
  ring

theorem Solved.symmetric (s : Solved f U) (b : ∀ x, f (-1/4-x) = -1/4-f x) :
    ∀ x z, U (-1/4-x,z) = -1/4-U (x,z) := by
  have p := reflected_period s.period
  have l := s.lip.xflip 0
  have h := reflected_energy s.period s.lip
  have fi : FiniteCost F (cell 1) (mirror U) :=
    (p.finite_translate zero_lt_one material l _ _).mpr (h.1.mpr s.finite)
  have en : energy F (cell 1) (mirror U) = energy F (cell 1) U :=
    (p.energy_translate zero_lt_one material l _ _).trans h.2
  have bd (x z : ℝ) (hz : z ≤ 0) : mirror U (x,z) = f x := by
    rw [mirror_formula,s.bottom _ _ hz,b]; ring
  have c : Secant (mirror U) := by
    intro x y hx hy
    have r := reflected_cone s.cone (x.1+1/4,x.2) (y.1+1/4,y.2) hx hy
    simp only [add_sub_add_right_eq_sub] at r
    simpa only [mirror,shift,add_sub_add_right_eq_sub] using r
  have v : Solved f (mirror U) :=
    ⟨⟨⟨l.shift _ _,c,p.shift _ _,fun x => bd x _ le_rfl,fi⟩,
      fun Y y => en.trans_le (s.optimal Y y)⟩,bd⟩
  intro x z
  have eq := congrFun (s.unique v) (x,z)
  rw [mirror_formula] at eq
  linarith only [eq]

end
end DiamondDimerizationEntropy.DimerPlane
