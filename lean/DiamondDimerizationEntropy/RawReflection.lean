module

public import DiamondDimerizationEntropy.WallExpense
public import DiamondDimerizationEntropy.Overlay
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow (Foot W Wall large Good compatible trim wall loss expense P)
open Prism
variable {R : ℕ}

open Filter Topology
variable {n k : ℕ}

open CubicWindow (turn finite_test full_pos)
open ThermodynamicLimit

/-- After taking logarithms the common count of the free block cancels. -/
def reverse (v : Foot m) : Foot m := (v.1.rev,v.2.rev)
def inverse (u : Prices m) : Prices m := fun v => u (reverse v)

theorem reverse_twice : Function.Involutive (reverse (m:=m)) := by
  intro v; simp [reverse]

theorem turn_field (u : Prices m) : turn (field u) = field (inverse u) := by
  funext y
  apply congrArg exp
  unfold pairing
  rw [← Equiv.sum_comp reverse_twice.toPerm (fun v => inverse u v * ((y v).toNat - (1:ℝ)/4))]
  refine sum_congr rfl fun v _ => ?_
  change u v * _ = u (reverse (reverse v)) * _
  rw [reverse_twice v]
  rfl

theorem fixed_pos {e : Wall m} (he : Good e) (u : Prices m) :
    0 < (P m).mass e (field u) := by
  have x := (show 0 < (Fintype.card (Block (large m)):ℝ) by positivity).trans_le he
  have h : 0 < ((compatible e).card:ℝ) := pos_of_mul_pos_right x (loss_pos m).le
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp h)
  exact sum_pos (fun _ _ => field_pos _ _) ⟨trim a,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩⟩

theorem finite_logs (he : sIh ≤ sIc) (u : Prices m) :
    ∃ e : Wall m, Good e ∧ 2*fixedLog e u ≤
      freeLog u + freeLog (inverse u) + log (CubicWindow.expense m) := by
  obtain ⟨e,h,p⟩ := finite_test he m (field u) (field_pos u)
  rw [turn_field] at p
  have a := log_le_log (pow_pos (fixed_pos h u) 2) p
  have b := full_pos (field_pos u)
  have c := full_pos (field_pos (inverse u))
  rw [log_pow,log_mul (expense_pos m).ne' (mul_pos b c).ne',log_mul b.ne' c.ne'] at a
  norm_num only [Nat.cast_ofNat] at a
  exact ⟨e,h,by unfold fixedLog freeLog; linarith only [a]⟩

def axis (s : Bool) : ℕ → Bool := fun _ => s
def reflect (D : ℕ) (s : Bool) (p : Raw) : Raw :=
  if s then p else ((D:ℤ)-1-p.1,(D:ℤ)-1-p.2)

@[simp] theorem reflect_twice (D : ℕ) (s : Bool) (p : Raw) :
    reflect D s (reflect D s p) = p := by
  cases s <;> simp [reflect]
theorem reflect_square (D : ℕ) (s : Bool) (p : Raw) :
    reflect D s p ∈ square D ↔ p ∈ square D := by
  cases s <;> simp [reflect,mem_square]; omega
theorem reflect_deep (D b : ℕ) (s : Bool) (p : Raw) :
    Deep D b (reflect D s p) ↔ Deep D b p := by
  cases s <;> simp [reflect,Deep]; omega
theorem reflected_sum (D : ℕ) (s : Bool) (f : Raw → ℝ) :
    (∑ p ∈ square D, f (reflect D s p)) = ∑ p ∈ square D, f p := by
  exact sum_bij' (fun p _ => reflect D s p) (fun p _ => reflect D s p)
    (fun p hp => (reflect_square _ _ _).mpr hp)
    (fun p hp => (reflect_square _ _ _).mpr hp)
    (fun p _ => reflect_twice _ _ _) (fun p _ => reflect_twice _ _ _) (fun _ _ => rfl)

def offer (m : ℕ) (s : Bool) (g : Raw → ℝ) := prices m (g ∘ reflect (width m) s)
def value (m : ℕ) (s : Bool) (g : Raw → ℝ) := freeLog (offer m s g)

theorem inv_offer (m : ℕ) (s : Bool) (g : Raw → ℝ) :
    inverse (offer m s g) = offer m (!s) g := by
  funext p
  apply congrArg g
  have r (x : Honey.Side m) : (x.rev.val : ℤ) = width m - 1 - x.val := by
    simp [Fin.rev,width]; omega
  cases s <;> simp [reflect,reverse,coord] <;> omega

theorem value_submod (m : ℕ) (s : Bool) (f g : Raw → ℝ) :
    value m s (f ⊓ g) + value m s (f ⊔ g) ≤ value m s f + value m s g :=
  submod (offer m s f) (offer m s g)

def orient (D : ℕ) (s : Bool) (A : Rows) : Rows :=
  fun k p => A k (reflect D s p)
def orientFun {α : Type} (D : ℕ) (s : Bool) (f : ℕ → Raw → α) :=
  fun k p => f k (reflect D s p)
def orientIndex (s : Bool) (i : Index k R) : Index k R :=
  if s then i else (i.1,i.2.1.rev,i.2.2.rev)

theorem reflect_pos (s : Bool) (i : Index k R) (x : Tile d) :
    reflect (R*width d) s (pos (axis s) i x) = pos plus (orientIndex s i) x := by
  cases s
  · have t (j : Fin R) : ((R*width d:ℕ):ℤ) - 1 - base j.val d = base j.rev.val d := by
      have f : (j.rev.val:ℤ) = R - 1 - (j.val:ℤ) := by simp [Fin.rev]; omega
      unfold base
      push_cast
      rw [f]
      ring
    ext <;> simp only [reflect,orientIndex,pos,axis,plus,Prism.sign,ite_true,Bool.false_eq_true,
      ite_false,neg_mul,one_mul] <;> linarith [t i.2.1,t i.2.2]
  rfl

theorem reflect_pos' (s : Bool) (i : Index k R) (x : Tile d) :
    reflect (R*width d) s (pos plus i x) = pos (axis s) (orientIndex s i) x := by
  have e := reflect_pos s (orientIndex s i) x
  rw [show orientIndex s (orientIndex s i) = i by cases s <;> simp [orientIndex]] at e
  rw [← e,reflect_twice]

theorem level_orient (s : Bool) (i : Index k R) (x : Tile d) :
    level (orientIndex s i) x = level i x := by cases s <;> rfl

end
end DiamondDimerizationEntropy.Blocks
