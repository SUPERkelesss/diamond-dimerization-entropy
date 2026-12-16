module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairSeen.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairCompare
import Mathlib.Tactic.Linarith

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

variable (D : Finset Cell) {q : Double} {d : Labels} (r : Routing diamond D q d)

def seen (r : Routing diamond D q d) (n : ℕ) (x : Cell) : ℝ := by
  classical
  exact if ∃ t < n, visits D r x t then 1 else 0

theorem seen_range (n : ℕ) (x : Cell) : 0 ≤ seen D r n x ∧ seen D r n x ≤ 1 := by
  unfold seen
  split <;> simp

theorem seen_mono {n m : ℕ} (h : n ≤ m) (x : Cell) : seen D r n x ≤ seen D r m x := by
  unfold seen
  split
  · next ht =>
      obtain ⟨t,lt,hv⟩ := ht
      rw [ite_eq_left ⟨t,lt.trans_le h,hv⟩]
  · split <;> simp

theorem late_seen {L n : ℕ} (le : L < 2*n) (x : Cell) :
    late D r L n x = seen D r (2*n) x - seen D r (L+1) x := by
  unfold late seen
  split
  · next hl =>
      obtain ⟨t,lo,hi,hv⟩ := hl
      rw [ite_eq_left ⟨t,hi,hv⟩,ite_eq_right (by
        rintro ⟨s,hs,sv⟩
        have := Trail.Hit.unique hv sv
        omega),sub_zero]
  · next hl =>
      have eq : (∃ t < 2*n, visits D r x t) ↔ ∃ t < L+1, visits D r x t := by
        constructor
        · rintro ⟨t,ht,hv⟩
          exact ⟨t,Nat.lt_succ_of_le (le_of_not_gt fun h => hl ⟨t,h,ht,hv⟩),hv⟩
        · rintro ⟨t,ht,hv⟩
          exact ⟨t,ht.trans_le le,hv⟩
      split
      · next ht => rw [ite_eq_left (eq.mp ht),sub_self]
      · next ht => rw [ite_eq_right (mt eq.mpr ht),sub_self]

theorem small_rise (f : ℕ → ℝ) (up : ∀ n, f n ≤ 1) (hf : Monotone f)
    {ε : ℝ} (he : 0 < ε) : ∃ L, ∀ n, f n - f (L+1) ≤ ε := by
  have bd : BddAbove (Set.range f) := ⟨1,by rintro _ ⟨i,rfl⟩; exact up i⟩
  by_contra h
  push Not at h
  have e : sSup (Set.range f) ≤ sSup (Set.range f) - ε := by
    apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨i,rfl⟩
    obtain ⟨n,hn⟩ := h i
    linarith only [hn,hf (Nat.le_succ i),le_csSup bd (Set.mem_range_self n)]
  linarith

theorem small_drop (f : ℕ → ℝ) (down : ∀ n, 0 ≤ f n) (_hd : ∀ n, f (2*n) ≤ f n)
    {ε : ℝ} (he : 0 < ε) (N : ℕ) : ∃ n ≥ N, f n - f (2*n) ≤ ε := by
  let A := f '' Set.Ici N
  have bd : BddBelow A := ⟨0,by rintro _ ⟨i,_,rfl⟩; exact down i⟩
  by_contra h
  push Not at h
  have e : sInf A + ε ≤ sInf A := by
    apply le_csInf (show A.Nonempty from ⟨f N,N,Set.self_mem_Ici,rfl⟩)
    rintro _ ⟨i,hi,rfl⟩
    change N ≤ i at hi
    have mem : f (2*i) ∈ A := ⟨2*i,show N ≤ 2*i by omega,rfl⟩
    linarith only [h i hi,csInf_le bd mem]
  linarith

end
end DiamondDimerizationEntropy.PairGraph
