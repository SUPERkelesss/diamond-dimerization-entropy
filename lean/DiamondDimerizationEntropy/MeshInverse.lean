module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshInverse.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshSheet

/-! Lift a conserved mesh flow back to the four marks. Averaging two
adjacent vertical fluxes permits a local inverse, including on even
cycles. No division by a Fourier multiplier is involved. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open PairGraph (Tilt)
noncomputable section

variable {G : Type} [AddCommGroup G] (x y : G)

def pair (f : G → ℝ) (p : G) := (f p + f (p+x))/2
def unlat (s : Bool) (q : G → ℝ) (p : G) := if s then q (p-y) else -q p

def make (s : Bool) (b j q : G → ℝ) (p : G) :=
  let w := unlat y s q
  let d := fun r => w r-b r
  marks s (pair x b p) (j p + (d (p+x)-d p)/2) (orient s (pair x w p))

theorem make_sum (s : Bool) (b j q : G → ℝ) (p : G) : ∑ i, make x y s b j q p i = 1 :=
  marks_sum _ _ _ _

theorem make_B (s : Bool) (b j q : G → ℝ) (p : G) :
    B (make x y s b j q p) = pair x b p := by simp [B,make,marks]

theorem make_W (s : Bool) (b j q : G → ℝ) (p : G) :
    W (make x y s b j q p) = pair x (unlat y s q) p := by simp [W,make,marks]

theorem make_plus (s : Bool) (b j q : G → ℝ) (p : G) :
    plus s (make x y s b j q p) = (unlat y s q (p+x)-b (p+x)+j p)/2 := by
  cases s <;> simp [plus,make,marks,pair] <;> ring

theorem make_minus (s : Bool) (b j q : G → ℝ) (p : G) :
    minus s (make x y s b j q p) = (unlat y s q p-b p-j p)/2 := by
  cases s <;> simp [minus,make,marks,pair] <;> ring

theorem make_fwd (s : Bool) (b j q : G → ℝ) :
    fwd x s (make x y s b j q) = pair x j := by
  funext p
  rw [fwd,make_plus,make_minus,pair]; ring

theorem make_lat (s : Bool) (b j q : G → ℝ) :
    lat y s (make x y s b j q) = pair x q := by
  funext p
  cases s <;> simp [lat,make_W,pair,unlat,add_right_comm p y x]
  ring

theorem pair_diff (f : G → ℝ) (p : G) :
    diff y (pair x f) p = (diff y f p + diff y f (p+x))/2 := by
  have e : p-y+x = p+x-y := by abel
  rw [diff,pair,pair,e,diff,diff]
  ring

namespace Flow
variable (U : Flow G) (σ : ℕ → Bool)

def rebuild (k : ℕ) := make x y (σ k) (U.b (k+1)) (U.j k) (U.q k)

theorem rebuild_B (k : ℕ) (p : G) :
    B (U.rebuild x y σ k p) = pair x (U.b (k+1)) p := make_B _ _ _ _ _ _ _

variable {x y U} {H : ℕ}

theorem Div.rebuild_down (h : U.Div x y 1 H) {k} (hk : k < H) (p : G) :
    down x y (σ k) (U.rebuild x y σ k) p = pair x (U.b k) p := by
  rw [balance x y (σ k) (U.rebuild x y σ k) p (make_sum _ _ _ _ _ _ _),rebuild_B]
  simp only [rebuild,make_fwd,make_lat,pair_diff]
  rw [pair,pair,h k hk p,h k hk (p+x)]
  ring

end Flow
end
end DiamondDimerizationEntropy.Mesh
