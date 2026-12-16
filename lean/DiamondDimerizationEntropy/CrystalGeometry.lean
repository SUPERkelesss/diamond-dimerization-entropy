module

public import DiamondDimerizationEntropy.TranslationGraph
public import Mathlib.Analysis.Real.Sqrt

/-!
Ideal tetrahedral crystals in integer coordinates.
The horizontal basis vectors make an angle of 60 degrees, and the unit
of length is the nearest-neighbour distance. The quadratic form below
gives 27 times the usual squared Euclidean length.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Crystal
open Grid3 PhysicalBoxes Translation
noncomputable section

def form (x y z : ℤ) : ℤ := 8*(x^2+x*y+y^2)+3*z^2

def cart (u : Cell) : ℝ × ℝ × ℝ :=
  (Real.sqrt (2/27) * (2*u.1 + (u.2.1:ℝ)), Real.sqrt (2/9) * u.2.1, (u.2.2:ℝ)/3)

theorem euclidean (u v : Cell) :
    (form (v.1-u.1) (v.2.1-u.2.1) (v.2.2-u.2.2) : ℝ) =
      27 * (((cart v).1 - (cart u).1)^2 + ((cart v).2.1 - (cart u).2.1)^2 +
        ((cart v).2.2 - (cart u).2.2)^2) := by
  unfold form cart
  push_cast
  rw [← mul_sub,← mul_sub,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/27),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/9)]
  ring

theorem small {x y z : ℤ} (h : form x y z ≤ 27) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ -3 ≤ z ∧ z ≤ 3 := by
  unfold form at h
  have a : x^2 ≤ 4 := by nlinarith [sq_nonneg (x+2*y),sq_nonneg z]
  have b : y^2 ≤ 4 := by nlinarith [sq_nonneg (2*x+y),sq_nonneg z]
  have c : z^2 ≤ 9 := by nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem triangular {i j s : ℤ} (hs : s = 1 ∨ s = -1)
    (b : form (3*i-s) (3*j-s) (-1) ≤ 27) :
    (i = 0 ∧ j = 0) ∨ (i = s ∧ j = 0) ∨ (i = 0 ∧ j = s) := by
  obtain ⟨a,c,d,e,_⟩ := small b
  have t : ¬(i = s ∧ j = s) := by
    rintro ⟨rfl,rfl⟩
    rcases hs with rfl|rfl <;> norm_num [form] at b
  omega

/-- A repeat and its phase determine a physical layer. The registry
advances by one third of a diagonal of the horizontal unit cell. -/
structure Geometry (T : Type) where
  layer : ℤ → T → ℤ
  registry : ℤ → ℤ

variable {T : Type} (S : Geometry T) (P : Pattern T)

def bump (P : Pattern T) (d : T) : ℤ := if P.carry d then 1 else 0

def sign (P : Pattern T) (d : T) : ℤ := if P.sign d then 1 else -1

structure Realizes : Prop where
  inj : ∀ {m n : ℤ} {d t}, S.layer m d = S.layer n t → m = n ∧ d = t
  next : ∀ m d, S.layer (m + bump P d) (P.step d) = S.layer m d + 1
  step : ∀ m d, S.registry (S.layer m d + 1) = S.registry (S.layer m d) + sign P d

def cubic : Geometry Unit where
  layer m _ := m
  registry m := m

def hexagonal : Geometry Bool where
  layer m d := 2*m + d.toNat
  registry m := m % 2

theorem cubic_valid : Realizes cubic ic where
  inj e := ⟨e,Subsingleton.elim ..⟩
  next _ _ := rfl
  step _ _ := rfl

theorem hexagonal_valid : Realizes hexagonal ih where
  inj := by
    intro m n d t e
    cases d <;> cases t <;> simp [hexagonal] at e ⊢ <;> omega
  next := by
    intro m d
    cases d <;> simp [hexagonal,bump,ih]; omega
  step := by
    intro m d
    cases d <;> simp [hexagonal,sign,ih]; omega

abbrev Atoms (T : Type) := Bool × Cell × T

/-- The U atom (true) lies on the triangular grid of this layer.
The V atom (false) is directly below the U atom of the next layer. -/
def position (v : Atoms T) : Cell :=
  let m := S.layer v.2.1.2.2 v.2.2
  let q : ℤ := if v.1 then 0 else 1
  (3*v.2.1.1 + S.registry (m+q),3*v.2.1.2.1 + S.registry (m+q),4*m+q)

def translate (z : Cell) (a : Atoms T) : Atoms T := (a.1,a.2.1+z,a.2.2)

/-- A full repeat of the cubic stacking shifts the horizontal registry. -/
theorem cubic_translation (a : Atoms Unit) (z : Cell) :
    position cubic (translate z a) =
      position cubic a + (3*z.1+z.2.2,3*z.2.1+z.2.2,4*z.2.2) := by
  rcases a with ⟨s,x,t⟩
  cases s <;> simp [position,cubic,translate,Prod.ext_iff] <;> omega

/-- A full repeat of the hexagonal stacking consists of two layers. -/
theorem hexagonal_translation (a : Atoms Bool) (z : Cell) :
    position hexagonal (translate z a) =
      position hexagonal a + (3*z.1,3*z.2.1,8*z.2.2) := by
  rcases a with ⟨s,x,t⟩
  cases s <;> simp [position,hexagonal,translate,Prod.ext_iff] <;> omega

def distance27 (u v : Atoms T) : ℤ :=
  let a := position S u
  let b := position S v
  form (b.1-a.1) (b.2.1-a.2.1) (b.2.2-a.2.2)

theorem symmetric (u v : Atoms T) : distance27 S u v = distance27 S v u := by
  unfold distance27 form
  ring

def nearest : SimpleGraph (Atoms T) where
  Adj u v := u ≠ v ∧ distance27 S u v ≤ 27
  symm := ⟨fun u v h => ⟨Ne.symm h.1,by rw [symmetric]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end
end DiamondDimerizationEntropy.Crystal
