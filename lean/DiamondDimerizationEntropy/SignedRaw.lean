module

public import DiamondDimerizationEntropy.RawReflection
public import DiamondDimerizationEntropy.PrismWrap
public import DiamondDimerizationEntropy.PrismScore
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

variable {T S H : ℕ} {s : Bool} {A : Rows} {B : ℕ → Raw → Tilt} {f : ℕ → Raw → ℝ}

theorem reflect_hop (S : ℕ) (s : Bool) (p : Raw) (j : Fin 3) :
    reflect S s (p + hop s j) = reflect S s p + hop true j := by
  cases s <;> fin_cases j <;> ext <;> simp [reflect,hop,Prism.sign] <;> ring

theorem reflect_hop' (S : ℕ) (s : Bool) (p : Raw) (j : Fin 3) :
    reflect S s (p + hop true j) = reflect S s p + hop s j := by
  rw [← show reflect S s (reflect S s p + hop s j) = p + hop true j by
    rw [reflect_hop,reflect_twice],reflect_twice]

@[simp] theorem orient_twice (S : ℕ) (s : Bool) (A : Rows) :
    orient S s (orient S s A) = A := by
  funext k p; simp only [orient,reflect_twice]

theorem oriented (s : Bool) (a : Valid plus H S A) : Valid (axis s) H S (orient S s A) := by
  constructor
  · exact fun k hk p hp => a.ok k hk _ ((reflect_square _ _ _).mpr hp)
  · intro k hk p hp j hq
    have e := (reflect_square S s _).mpr hq
    simp only [orient,axis,reflect_hop] at e ⊢
    exact a.hor _ hk _ ((reflect_square _ _ _).mpr hp) _ e
  exact fun k hk p hp => a.ver _ hk _ ((reflect_square _ _ _).mpr hp)

theorem straight (a : Valid (axis s) H S A) : Valid plus H S (orient S s A) := by
  constructor
  · exact fun k hk p hp => a.ok k hk _ ((reflect_square _ _ _).mpr hp)
  · intro k hk p hp j hq
    have e := (reflect_square S s _).mpr hq
    simp only [orient,plus,reflect_hop'] at e ⊢
    exact a.hor _ hk _ ((reflect_square _ _ _).mpr hp) _ e
  exact fun k hk p hp => a.ver _ hk _ ((reflect_square _ _ _).mpr hp)

theorem confined_orient (s : Bool) (c : Confined m n A) :
    Confined m n (orient (width m) s A) := by
  intro k hk p hp no
  refine c _ hk _ ((reflect_square _ _ _).mpr hp) ?_
  simpa only [Inner,reflect_deep] using no

theorem orient_mean (s : Bool) (a : Averaged plus T R d A B) :
    Averaged (axis s) T R d (orient (R*width d) s A) (orientFun (R*width d) s B) := by
  intro i x
  simpa only [orientFun,orient,reflect_pos,level_orient] using a (orientIndex s i) x

theorem straight_credit (h : Earns (axis s) T R d A f) :
    Earns plus T R d (orient (R*width d) s A) (orientFun (R*width d) s f) := by
  intro i x
  simpa only [Credit,orientFun,orient,reflect_pos',level_orient] using h (orientIndex s i) x

theorem reward_orient (S : ℕ) (s : Bool) (g : Raw → ℝ) (A : Rows) :
    Prism.reward S g (orient S s A) = Prism.reward S (g ∘ reflect S s) A := by
  rw [Prism.reward,← reflected_sum S s,Prism.reward]
  simp only [bottom,orient,reflect_twice,Function.comp_apply]

theorem total_orient (S H : ℕ) (s : Bool) (f : ℕ → Raw → ℝ) :
    total H S (orientFun S s f) = total H S f :=
  sum_congr rfl fun k _ => reflected_sum S s (f k)

theorem avg_take (h : T ≤ R) (a : Averaged plus R R d A B) :
    Averaged plus T R d A B := by
  intro i x
  exact a (Fin.castLE h i.1,i.2) x

theorem valid_take {σ : ℕ → Bool} (h : H ≤ S) (a : Valid σ S S A) :
    Valid σ H S A :=
  ⟨fun k hk => a.ok k (hk.trans_le h),fun k hk => a.hor k (hk.trans_le h),
    fun k hk => a.ver k (hk.trans_le h)⟩

theorem bill_take (h : T ≤ R) (a : Valid plus (R*width d) (R*width d) A)
    (avg : Averaged plus R R d A B) :
    total (T*width d) (R*width d) (penalty B) ≤ bill (R*width d) (R*width d) B := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_le_mul_right _ h))
  intro k hk _
  exact sum_nonneg fun p hp => (charge_bounds (avg.mem a (mem_range.mp hk) hp)).1

theorem signed_upper {ε : ℝ} (h : width m = R*width d) (hd : 0 < d)
    (good : GoodSize d ε) (s : Bool) (g : Raw → ℝ) (ht : T ≤ R) :
    ∃ A B, Valid (axis s) (T*width d) (R*width d) A ∧ Averaged (axis s) T R d A B ∧
      value m s g ≤ score (T*width d) (R*width d) g A (penalty B) +
        volume (R*width d) (R*width d) * (rimFrac d+ε) := by
  obtain ⟨A,B,a,av,b⟩ := upper h hd good (g ∘ reflect (width m) s)
  refine ⟨_,_,oriented s (valid_take (Nat.mul_le_mul_right _ ht) a),
    orient_mean s (avg_take ht av),?_⟩
  rw [score,reward_orient,show penalty (orientFun (R*width d) s B) =
      orientFun (R*width d) s (penalty B) from rfl,total_orient]
  unfold value offer
  rw [← h] at b ⊢
  have q := bill_take ht a av
  rw [← h] at q
  exact b.trans (add_le_add_left (sub_le_sub_left q _) _)

end
end DiamondDimerizationEntropy.Blocks
