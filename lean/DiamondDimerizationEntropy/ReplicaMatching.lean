module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaMatching.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaDual

/-! Approximate duality for cutting an arbitrary matching of wires.
The price variables are independent, one per wire. The loss does not
depend on the remaining graph or on any of its stub activities. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset Real
noncomputable section

variable {Ω ι κ : Type*} [Fintype Ω]
variable (b : Ω → ι → Bool) (u v : κ → ι)

structure Matching (s : Finset ι) (w : Finset κ) : Prop where
  first : ∀ e ∈ w, u e ∈ s
  second : ∀ e ∈ w, v e ∈ s
  inju : Set.InjOn u w
  injv : Set.InjOn v w
  apart : ∀ e ∈ w, ∀ f ∈ w, u e ≠ v f

def gate (w : Finset κ) (x : Ω) := ∏ e ∈ w, cross (b x (u e)) (b x (v e))

def shift (w : Finset κ) (t : κ → ℝ) (x : Ω) :=
  ∑ e ∈ w, t e * defect (b x (u e)) (b x (v e))

variable {b u v} {s : Finset ι} {w : Finset κ} {T : Ω → ℝ}

theorem Matching.mono (m : Matching u v s w) {d : Finset κ} (h : d ⊆ w) :
    Matching u v s d :=
  ⟨fun e he => m.first e (h he),fun e he => m.second e (h he),
    m.inju.mono h,m.injv.mono h,fun e he f hf => m.apart e (h he) f (h hf)⟩

theorem Matching.prices (m : Matching u v s w) (p : Positive b T s) (t : κ → ℝ) :
    Positive b (fun x => T x * exp (shift b u v w t x)) s := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa [shift] using p
  | @insert a w ha ih =>
    have h := (ih (m.mono (subset_insert _ _))).tilt
      (m.first a (mem_insert_self _ _)) (m.second a (mem_insert_self _ _)) (t a)
    convert h using 1
    funext x
    simp only [shift,sum_insert ha, exp_add]
    ring

theorem Matching.connect (m : Matching u v s w) (p : Positive b T s)
    {d : Finset ι} (ds : d ⊆ s) (outside : ∀ e ∈ w, u e ∉ d ∧ v e ∉ d) :
    Positive b (fun x => T x * gate b u v w x) d := by
  classical
  induction w using Finset.induction_on generalizing d with
  | empty => simpa [gate] using p.restrict ds
  | @insert a w ha ih =>
    have a0 : a ∈ insert a w := mem_insert_self _ _
    let D := insert (u a) (insert (v a) d)
    have h : Positive b (fun x => T x * gate b u v w x) D := by
      refine ih (m.mono (subset_insert _ _))
        (insert_subset (m.first a a0) (insert_subset (m.second a a0) ds)) ?_
      intro e he
      have e0 : e ∈ insert a w := mem_insert_of_mem he
      have ne : e ≠ a := fun h => ha (h ▸ he)
      have x := outside e e0
      simp only [D,mem_insert,not_or]
      exact ⟨⟨fun h => ne (m.inju e0 a0 h),m.apart e e0 a a0,x.1⟩,
        (m.apart a a0 e e0).symm,fun h => ne (m.injv e0 a0 h),x.2⟩
    have z := h.join (show u a ∈ D by simp [D]) (show v a ∈ D by simp [D])
      (m.apart a a0 a a0)
    have le : d ⊆ (D.erase (u a)).erase (v a) := by
      intro e he
      obtain ⟨hu,hv⟩ := outside a a0
      exact mem_erase.mpr ⟨fun h => hv (h ▸ he),mem_erase.mpr
        ⟨fun h => hu (h ▸ he), by simp [D,he]⟩⟩
    convert z.restrict le using 1
    funext x
    simp only [gate,prod_insert ha]
    ring

/-- The lower bound needs a single scalar estimate, valid at every
assignment of prices. It does not ask for an integral filling. -/
theorem Matching.dual (m : Matching u v s w) (p : Positive b T s) (nn : ∀ x, 0 ≤ T x)
    {z : ℝ} (h : ∀ t, z ≤ ∑ x, T x * exp (shift b u v w t x)) :
    z ≤ 2^w.card * ∑ x, T x * gate b u v w x := by
  classical
  induction w using Finset.induction_on generalizing s T z with
  | empty => simpa [shift,gate] using h 0
  | @insert a w ha ih =>
    have a0 : a ∈ insert a w := mem_insert_self _ _
    let T' := fun x => T x * cross (b x (u a)) (b x (v a))
    let s' := (s.erase (u a)).erase (v a)
    have p' : Positive b T' s' :=
      p.join (m.first a a0) (m.second a a0) (m.apart a a0 a a0)
    have mw := m.mono (subset_insert a w)
    have m' : Matching u v s' w := by
      refine { mw with first := ?_, second := ?_ }
      · intro e he
        have e0 : e ∈ insert a w := mem_insert_of_mem he
        exact mem_erase.mpr ⟨m.apart e e0 a a0,mem_erase.mpr
          ⟨fun h => ha (m.inju e0 a0 h ▸ he),mw.first e he⟩⟩
      · intro e he
        have e0 : e ∈ insert a w := mem_insert_of_mem he
        exact mem_erase.mpr ⟨fun h => ha (m.injv e0 a0 h ▸ he),mem_erase.mpr
          ⟨(m.apart a a0 e e0).symm,mw.second e he⟩⟩
    have nn' (x : Ω) : 0 ≤ T' x :=
      mul_nonneg (nn x) (by unfold cross; split <;> norm_num)
    have lower (t : κ → ℝ) : z/2 ≤ ∑ x, T' x * exp (shift b u v w t x) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      simp only [T',mul_right_comm (T _) (cross _ _) (exp _)]
      refine (mw.prices p t).price (fun x => mul_nonneg (nn x) (exp_pos _).le)
        (m.first a a0) (m.second a a0) (m.apart a a0 a a0) ?_
      intro r
      convert h (Function.update t a r) using 1
      refine sum_congr rfl fun x _ => ?_
      have hw : shift b u v w (Function.update t a r) x = shift b u v w t x := by
        refine sum_congr rfl fun e he => ?_
        rw [Function.update_of_ne (show e ≠ a from fun u => ha (u ▸ he))]
      rw [show shift b u v (insert a w) (Function.update t a r) x =
          r * defect (b x (u a)) (b x (v a)) + shift b u v w t x by
            rw [← hw]; simp only [shift,sum_insert ha,Function.update_self],
        exp_add]
      ring
    have bound := (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (ih m' p' nn' lower)
    rw [card_insert_of_notMem ha,pow_succ]
    convert bound using 1
    simp only [T',gate,prod_insert ha,← mul_assoc]
    ring

end
end DiamondDimerizationEntropy.Replica
