module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyPerm.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyLine

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Minors Finset
noncomputable section
variable {n k : ℕ} [NeZero n] (S T : Pick (Fin n) k)

abbrev Shift (k : ℕ) := Equiv.Perm (Fin k)

def Hits (e : Shift k) :=
  ∀ i, enum T (e i) = enum S i ∨ enum T (e i) = enum S i+1

instance (e : Shift k) : Decidable (Hits S T e) := by unfold Hits; infer_instance

def arrows (e : Shift k) : Choices n := fun j =>
  decide (∃ i, enum S i = j ∧ enum T (e i) ≠ j)

omit [NeZero n] in
theorem enum_mem (i : Fin k) : enum S i ∈ S.val := by
  rw [← Finset.mem_coe,← enum_range]
  exact ⟨i,rfl⟩

omit [NeZero n] in
theorem arrows_on (e : Shift k) (i : Fin k) :
    arrows S T e (enum S i) = true ↔ enum T (e i) ≠ enum S i := by
  simp only [arrows,decide_eq_true_eq,(enum S).injective.eq_iff,exists_eq_left]

omit [NeZero n] in
theorem arrows_off (e : Shift k) (j : Fin n) (hj : j ∉ S.val) :
    arrows S T e j = false := by
  apply Bool.eq_false_iff.mpr
  intro z
  obtain ⟨i,rfl,_⟩ := of_decide_eq_true z
  exact hj (enum_mem S i)

theorem arrows_dest {e : Shift k} (g : Hits S T e) (i : Fin k) :
    dest (arrows S T e) (enum S i) = enum T (e i) := by
  unfold dest
  simp only [arrows_on]
  split
  · next h => exact ((g i).resolve_left h).symm
  next h => exact (of_not_not h).symm

theorem arrows_bij {e : Shift k} (g : Hits S T e) :
    Set.BijOn (dest (arrows S T e)) ↑S.val ↑T.val := by
  rw [← enum_range,← enum_range]
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨e i,(arrows_dest S T g i).symm⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ eq
    rw [arrows_dest S T g,arrows_dest S T g] at eq
    exact congrArg _ (e.injective ((enum T).injective eq))
  · rintro _ ⟨i,rfl⟩
    refine ⟨_,⟨e.symm i,rfl⟩,?_⟩
    rw [arrows_dest S T g,e.apply_symm_apply]

theorem arrows_inj {e f : Shift k} (a : Hits S T e) (b : Hits S T f)
    (p : arrows S T e = arrows S T f) : e = f := by
  apply Equiv.ext
  intro i
  apply (enum T).injective
  rw [← arrows_dest S T a,← arrows_dest S T b,p]

theorem not_loop (hn : 2 ≤ n) (x : Fin n) : x+1 ≠ x := by
  have h : (1 : Fin n) ≠ 0 := by
    intro b
    have v := congrArg Fin.val b
    simp only [Fin.val_one',Fin.val_zero] at v
    rw [Nat.mod_eq_of_lt hn] at v
    omega
  exact fun e => h (add_left_cancel (a := x) (by simpa using e))

theorem arrows_surj (hn : 2 ≤ n) (X : Choices n) (inside : ∀ i, X i = true → i ∈ S.val)
    (g : Set.BijOn (dest X) ↑S.val ↑T.val) :
    ∃ e : Shift k, Hits S T e ∧ arrows S T e = X := by
  have z (i : Fin k) : ∃ j, enum T j = dest X (enum S i) := by
    rw [← Set.mem_range,enum_range]
    exact g.1 (enum_mem S i)
  choose e eq using z
  have inj : Function.Injective e := by
    intro i j h
    have d := congrArg (enum T) h
    rw [eq,eq] at d
    exact (enum S).injective (g.2.1 (enum_mem S i) (enum_mem S j) d)
  let p : Shift k := Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj)
  have q (i) : enum T (p i) = dest X (enum S i) := eq i
  refine ⟨p,fun i => ?_,?_⟩
  · rw [q]
    unfold dest; split <;> simp
  funext j
  by_cases hj : j ∈ S.val
  · obtain ⟨i,rfl⟩ := (show j ∈ Set.range (enum S) by rw [enum_range]; exact hj)
    apply Bool.eq_iff_iff.mpr
    rw [arrows_on,q]
    simp only [dest]
    split
    · next h => simp [h,not_loop hn]
    next h => simp [h]
  rw [arrows_off S T _ _ hj]
  exact (Bool.eq_false_iff.mpr (fun h => hj (inside _ h))).symm
end

end DiamondDimerizationEntropy.Honey
