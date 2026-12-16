module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshJoin.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshMass

/-! Concatenation with an exact match of normal currents at the seam.
Excess height can be filled at zero cost. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {U V : Flow G} {x y : G} {c : ℝ}
  {σ : ℕ → Bool} {t m : ℕ}

def rest (σ : ℕ → Bool) (t : ℕ) (k : ℕ) := σ (t+k)

def blank (G : Type) : Flow G := ⟨fun _ _ => 0,fun _ _ => 0,fun _ _ => 0⟩

theorem blank_sealed (x y : G) (c : ℝ) (σ : ℕ → Bool) (m : ℕ) :
    Sealed x y c σ m (blank G) := by
  refine ⟨⟨fun k _ p => by simp [blank,diff],?_,fun _ => by norm_num [blank]⟩,fun _ => rfl⟩
  intro k _ p
  simpa only [Flow.row,blank,zero_marks] using center_mem

def join (U : Flow G) (t : ℕ) (V : Flow G) : Flow G where
  b k := if k ≤ t then U.b k else V.b (k-t)
  j k := if k < t then U.j k else V.j (k-t)
  q k := if k < t then U.q k else V.q (k-t)

omit [AddCommGroup G] in
theorem join_left {k : ℕ} (hk : k < t) (p : G) :
    (join U t V).row σ k p = U.row σ k p := by
  simp only [Flow.row,join,ite_eq_left hk,ite_eq_left (show k+1 ≤ t from hk)]

omit [AddCommGroup G] in
theorem join_right (k : ℕ) (p : G) :
    (join U t V).row σ (t+k) p = V.row (rest σ t) k p := by
  simp [Flow.row,join,rest,show t+k+1-t = k+1 by omega]

omit [AddCommGroup G] in
theorem join_b (e : ∀ p, U.b t p = V.b 0 p) (k : ℕ) (p : G) :
    (join U t V).b (t+k) p = V.b k p := by
  cases k with
  | zero => simp [join,e]
  | succ k => simp [join]

theorem Free.join (a : Free x y c σ t U) (b : Free x y c (rest σ t) m V)
    (e : ∀ p, U.b t p = V.b 0 p) : Free x y c σ (t+m) (Mesh.join U t V) := by
  refine ⟨?_,?_,fun p => by simp only [Mesh.join,ite_eq_left (Nat.zero_le t)]; exact a.base p⟩
  · intro k hk p
    rcases lt_or_ge k t with h|h
    · simpa only [Mesh.join,ite_eq_left h,ite_eq_left h.le,ite_eq_left (show k+1 ≤ t from h)]
        using a.div k h p
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [join_b e,add_assoc,join_b e]
    simpa [Mesh.join] using b.div i (by omega) p
  intro k hk p
  rcases lt_or_ge k t with h|h
  · rw [join_left h]
    exact a.ok k h p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [join_right]
  exact b.ok i (by omega) p

theorem Sealed.join (a : Free x y c σ t U) (b : Sealed x y c (rest σ t) m V)
    (e : ∀ p, U.b t p = V.b 0 p) : Sealed x y c σ (t+m) (Mesh.join U t V) :=
  ⟨a.join b.toFree e,fun p => (join_b e _ p).trans (b.top p)⟩

variable [Fintype G]

omit [AddCommGroup G] in
theorem blank_energy (σ : ℕ → Bool) (m : ℕ) : energy (blank G) σ m = 0 := by
  simp only [energy,Flow.row,blank,zero_marks,charge,PairGraph.entropy_center,sub_self]
  simp

omit [AddCommGroup G] in
theorem blank_value (σ : ℕ → Bool) (m : ℕ) (g : G → ℝ) :
    (blank G).value σ m g = 0 := by
  rw [value_eq,blank_energy]
  simp [gain,blank]

omit [AddCommGroup G] in
theorem join_energy (U V : Flow G) (σ : ℕ → Bool) (t m : ℕ) :
    energy (join U t V) σ (t+m) = energy U σ t + energy V (rest σ t) m := by
  rw [energy,sum_range_add,energy,energy]
  congr 1
  · exact sum_congr rfl fun k hk => expect_congr rfl fun p _ => congrArg charge
      (join_left (mem_range.mp hk) p)
  simp only [join_right]

omit [AddCommGroup G] in
theorem join_value (U V : Flow G) (σ : ℕ → Bool) (t m : ℕ) (g : G → ℝ) :
    (join U t V).value σ (t+m) g = U.value σ t g - energy V (rest σ t) m := by
  rw [value_eq,value_eq,join_energy,← sub_sub]
  simp only [gain,join,ite_eq_left (Nat.zero_le t)]

theorem Sealed.pad (a : Sealed x y c σ t U) (h : t ≤ m) (g : G → ℝ) :
    ∃ V : Flow G, Sealed x y c σ m V ∧ V.value σ m g = U.value σ t g := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Mesh.join U t (blank G),Sealed.join a.toFree (blank_sealed _ _ _ _ _) a.top,?_⟩
  rw [join_value,blank_energy,sub_zero]

end
end DiamondDimerizationEntropy.Mesh
