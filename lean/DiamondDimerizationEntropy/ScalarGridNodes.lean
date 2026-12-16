module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridNodes.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FastTube
public import DiamondDimerizationEntropy.PlaneClass
public import DiamondDimerizationEntropy.HeightCompact

/-! A scalar current on a circle is a discrete gradient. Orient the second slope downwards so the finite divergence equation holds exactly. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

def coord (N i : ℕ) : ℝ := i/(N:ℝ)
def node (N : ℕ) (U : P → ℝ) (i k : ℕ) := U (coord N i,coord N k)
def dx (N : ℕ) (U : P → ℝ) (i k : ℕ) := N*(node N U (i+1) k-node N U i k)
def dz (N : ℕ) (U : P → ℝ) (i k : ℕ) := N*(node N U i k-node N U i (k+1))

def stencil (N : ℕ) (U : P → ℝ) (i k : ℕ) : P :=
  (dx N U i (k+1),dz N U (i+1) k)

def sample (N : ℕ) (U : P → ℝ) : Flow (ZMod N) where
  b k x := dx N U x.val k
  j k x := dz N U (x.val+1) k
  q := 0

structure Valid (a b B : ℝ) (t : ℕ) (J : Flow (ZMod N)) : Prop where
  mass : (𝔼 p, J.b 0 p) = B
  bd : ∀ k ≤ t, ∀ p, |J.b k p| ≤ a
  jd : ∀ k < t, ∀ p, |J.j k p| ≤ b
  div : J.Div 1 0 1 t

def Presents (N t : ℕ) (U : P → ℝ) (J : Flow (ZMod N)) :=
  (∀ k ≤ t, J.b k = (sample N U).b k) ∧ (∀ k < t, J.j k = (sample N U).j k)

def state (J : Flow (ZMod N)) (i k : ℕ) : P := (J.b (k+1) i,J.j k i)

omit [NeZero N] in
theorem coord_zero (N : ℕ) : coord N 0 = 0 := by simp [coord]

theorem coord_period (i : ℕ) (N : ℕ) [NeZero N] : coord N (i+N) = coord N i+1 := by
  rw [coord,coord,Nat.cast_add,add_div,div_self (res_pos N).ne']

theorem coord_step (i : ℕ) (N : ℕ) [NeZero N] : coord N (i+1)-coord N i = 1/(N:ℝ) := by
  simp [coord,add_div]

theorem node_period (p : Period 1 B U) (i k : ℕ) :
    node N U (i+N) k = node N U i k+B := by rw [node,coord_period,p]; rfl

theorem dx_bound (u : Lip a b U) (i k : ℕ) : |dx N U i k| ≤ a := by
  rw [dx,abs_mul,abs_of_pos (res_pos N)]
  refine (mul_le_mul_of_nonneg_left (u.x (coord N (i+1)) (coord N i) (coord N k))
    (res_pos N).le).trans_eq ?_
  rw [coord_step,abs_of_nonneg (by positivity)]
  have := res_pos N
  field_simp

theorem dz_bound (u : Lip a b U) (i k : ℕ) : |dz N U i k| ≤ b := by
  rw [dz,abs_mul,abs_of_pos (res_pos N)]
  refine (mul_le_mul_of_nonneg_left (u.z (coord N i) (coord N k) (coord N (k+1)))
    (res_pos N).le).trans_eq ?_
  rw [abs_sub_comm,coord_step,abs_of_nonneg (by positivity)]
  have := res_pos N
  field_simp

theorem stencil_mem (u : Lip a b U) (i k : ℕ) :
    stencil N U i k ∈ AngularDomination.rect a b := ⟨dx_bound u _ _,dz_bound u _ _⟩

omit [NeZero N] in
theorem Presents.state_eq (h : Presents N t U J) (hi : i < N) (hk : k < t) :
    state J i k = stencil N U i k := by
  rw [state,h.1 _ hk,h.2 _ hk]
  simp only [sample,ZMod.val_natCast_of_lt hi,stencil]

end
end DiamondDimerizationEntropy.ScalarGrid
