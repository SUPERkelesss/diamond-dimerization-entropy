module

public import DiamondDimerizationEntropy.MeshBalance

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Prism Finset Filter Topology OpenRouting SurfaceBlocks
open PairGraph (domain bulkP)
open Blocks (axis shell sideLoss wallLoss bulkLoss)
open scoped BigOperators
noncomputable section

variable {L H N n d l m R T v D K A W : ℕ} {ε C r η : ℝ}
open ThermodynamicLimit

def surfaceLoss (W H N d n v : ℕ) (ε C : ℝ) :=
  bulkLoss W d ε + sideLoss W (H*N) (v+2*d) (N*C) +
    wallLoss W (shell n+2*d) ε

structure Scale (L H d N m n R T v : ℕ) (ε C r η : ℝ) : Prop extends
    Cavity m n d R T v ε r where
  ht : T*width d = H*N
  multiple : L*N ∣ R*width d
  loss : Real.log (CubicWindow.expense m) ≤ area (R*width d)*(N*η)
  sides : surfaceLoss (R*width d) H N d n v ε C ≤ area (R*width d)*(N*(3*η))

def scaledLoss (_H N d T l : ℕ) (r C η : ℝ) :=
  N*η + meshLoss T d r (N*C/width d) (2*l*(C/width d)) (C/width d) + N*C*r

theorem scaled_bound (ht : T*width d = H*N) (hc : 0 ≤ C)
    (a : (4*(l:ℝ)+1)*C ≤ N*η) (b : r*(3*C+2*H*bulkP 0) ≤ η) :
    scaledLoss H N d T l r C η ≤ N*(3*η) := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have eq : (T:ℝ)*width d = H*(N:ℝ) := by exact_mod_cast ht
  have z : scaledLoss H N d T l r C η = N*η +
      N*(r*(3*C+2*H*bulkP 0)) + (2*(l:ℝ)+1)*C := by
    unfold scaledLoss meshLoss
    rw [show (T:ℝ) = H*(N:ℝ)/width d from (eq_div_iff w.ne').mpr eq]
    field_simp; ring
  rw [z]
  linarith only [a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hc]

variable [NeZero L] [NeZero N]

theorem Scale.compare (a : Scale L H d N m n R T v ε C r η) (s : Bool)
    (odd : Odd N) (hε : 0 < ε) (hε' : ε ≤ 1) (hc : 0 ≤ C) (he : 0 < η)
    (btop : CanSeal L H N C η) (hl : 0 < l) (hx : l ≤ N) (hr : 0 < r) (hr' : r ≤ 1)
    (small : 200*width d*(height N (L*N) l/l) ≤ r*r)
    (radius_err : (4*(l:ℝ)+1)*C ≤ N*η) (rounding : r*(3*C+2*H*bulkP 0) ≤ η)
    {g : Space L N → ℝ} (hg : Test L N C g) :
    Bracket m s (g ∘ proj (X L N) (Y L N))
      (area (R*width d) * price (X L N) (Y L N) (axis s) (H*N) g)
      (area (R*width d) * (N*(6*η))) := by
  have w : (0:ℝ) < width d := by unfold width; positivity
  have hY : l ≤ L*N := hx.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  have c : Chart (X L N) (Y L N) (R*width d) :=
    (rect_chart odd (dvd_mul_left N L)).multiple a.multiple
  let f : Space L N → ℝ := fun z => g z / width d
  have b (p) : |f p| ≤ N*C/width d := by
    rw [show f p = g p/width d from rfl,abs_div,abs_of_pos w]
    exact div_le_div_of_nonneg_right (hg.1 _) w.le
  have grad : Grad (X L N) (Y L N) (C/width d) f := by
    intro z v hv
    unfold f
    rw [← sub_div,abs_div,abs_of_pos w]
    exact div_le_div_of_nonneg_right (hg.2 _ _ hv) w.le
  have e : magnify d f = g := funext fun z => mul_div_cancel₀ _ w.ne'
  have u := a.toCavity.bracket c s b grad (has_kernel hl hx hY)
    (kernel_approx hl hx hY grad) hr hr' small hε hε' (by positivity : (0:ℝ) ≤ N*η)
  rw [a.ht,e,show potential (X L N) (Y L N) d f = g ∘ proj (X L N) (Y L N) from
    congrArg (· ∘ proj (X L N) (Y L N)) e,mul_div_cancel₀ _ w.ne'] at u
  have k := u (fun U p => by
    obtain ⟨V,h,t⟩ := btop hg p
    exact t.trans (add_le_add_left (h.le_price g) _))
  refine k.mono ?_
  have ap : 0 ≤ area (R*width d) := by unfold area; positivity
  have z := mul_le_mul_of_nonneg_left (scaled_bound a.ht hc radius_err rounding) ap
  have y := a.sides
  unfold scaledLoss at z
  unfold totalLoss
  unfold surfaceLoss at y
  linarith only [z,y]

end
end DiamondDimerizationEntropy.Mesh
