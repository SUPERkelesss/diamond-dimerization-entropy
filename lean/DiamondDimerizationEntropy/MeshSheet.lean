module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSheet.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshFlux

/-! The exact one-layer change of variables. On a sheared sheet the
two nonzero horizontal offsets go to x+1 and x-1. The zero offset
goes backwards by one signed step in y. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open PairGraph (Tilt domain)
noncomputable section
variable {G : Type} [AddCommGroup G] (x y : G)

def jump (s : Bool) (i : Fin 3) : G :=
  if i = 0 then -orient s y else if i = 1 then orient s x else -orient s x

def W (a : Tilt) := 1/4-a 0
def B (a : Tilt) := a 3-1/4
def J (s : Bool) (a : Tilt) := orient s (a 1-a 2)
def Q (s : Bool) (a : Tilt) := orient s (W a)

def plus (s : Bool) (a : Tilt) := (if s then a 1 else a 2)-1/4
def minus (s : Bool) (a : Tilt) := (if s then a 2 else a 1)-1/4

theorem reconstruct {a : Tilt} (s : Bool) (h : ∑ i, a i = 1) :
    marks s (B a) (J s a) (Q s a) = a := by
  rw [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [marks,B,J,Q,W] <;> linarith

def fwd (s : Bool) (a : G → Tilt) (p : G) := plus s (a p) - minus s (a (p+x))

def lat (s : Bool) (a : G → Tilt) (p : G) := if s then W (a (p+y)) else -W (a p)

def down (s : Bool) (a : G → Tilt) (p : G) :=
  W (a (p+orient s y)) - plus s (a (p-x)) - minus s (a (p+x))

theorem down_eq (s : Bool) (a : G → Tilt) (p : G) :
    down x y s a p = 3/4 - a (p-jump x y s 0) 0 - a (p-jump x y s 1) 1 -
      a (p-jump x y s 2) 2 := by
  cases s <;> simp [down,W,plus,minus,jump,sub_eq_add_neg] <;> ring

theorem balance (s : Bool) (a : G → Tilt) (p : G) (h : ∑ i, a p i = 1) :
    down x y s a p = B (a p) + (diff x (fwd x s a) p + diff y (lat y s a) p) := by
  rw [Fin.sum_univ_four] at h
  cases s <;> simp [down,diff,fwd,lat,W,plus,minus,B,sub_eq_add_neg] <;> linarith

def collect (σ : ℕ → Bool) (a : ℕ → G → Tilt) : Flow G where
  b
    | 0 => down x y (σ 0) (a 0)
    | k+1 => fun p => B (a k p)
  j k := fwd x (σ k) (a k)
  q k := lat y (σ k) (a k)

structure Stack (σ : ℕ → Bool) (H : ℕ) (a : ℕ → G → Tilt) : Prop where
  ok : ∀ k < H, ∀ p, a k p ∈ domain
  ver : ∀ k, k+1 < H → ∀ p, down x y (σ (k+1)) (a (k+1)) p = B (a k p)

variable {x y} {σ : ℕ → Bool} {H : ℕ} {a : ℕ → G → Tilt}

theorem Stack.below (h : Stack x y σ H a) {k} (hk : k < H) (p : G) :
    (collect x y σ a).b k p = down x y (σ k) (a k) p := by
  cases k with
  | zero => rfl
  | succ k => exact (h.ver k hk p).symm

theorem Stack.div (h : Stack x y σ H a) : (collect x y σ a).Div x y 1 H := by
  intro k hk p
  rw [h.below hk,one_mul]
  exact balance x y _ _ _ (h.ok _ hk p).2

theorem down_of_rows {s : Bool} {u : G → Tilt} {v : G → Tilt}
    (ok : ∀ p, u p ∈ domain)
    (wire : ∀ p (j : Fin 3), v p j.castSucc = u (p+jump x y s j) j.castSucc) (p : G) :
    down x y s v p = B (u p) := by
  have e (j : Fin 3) : v (p-jump x y s j) j.castSucc = u p j.castSucc := by
    rw [wire,sub_add_cancel]
  have t := (ok p).2
  rw [Fin.sum_univ_four] at t
  rw [down_eq,B]
  have h₀ : v (p-jump x y s 0) 0 = u p 0 := e 0
  have h₁ : v (p-jump x y s 1) 1 = u p 1 := e 1
  have h₂ : v (p-jump x y s 2) 2 = u p 2 := e 2
  rw [h₀,h₁,h₂]
  linarith

end
end DiamondDimerizationEntropy.Mesh
