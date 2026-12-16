module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshCompact.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshRules

/-! Compact representation of the feasible set. Coefficients above
the height cut are immaterial and may all be set to zero. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] {x y : G} {T : ℕ} {σ : ℕ → Bool} {U : Flow G}

abbrev Coeffs (G : Type) := ℕ → G → ℝ × ℝ × ℝ

def decode (a : Coeffs G) : Flow G where
  b k p := (a k p).1
  j k p := (a k p).2.1
  q k p := (a k p).2.2

def box (G : Type) : Set (Coeffs G) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => (Set.Icc (-1:ℝ) 1) ×ˢ
    ((Set.Icc (-1:ℝ) 1) ×ˢ (Set.Icc (-1:ℝ) 1))

def record (x y : G) (σ : ℕ → Bool) (T : ℕ) :=
  box G ∩ {a | Sealed x y 1 σ T (decode a)}

omit [AddCommGroup G] in
theorem cont_row (σ : ℕ → Bool) (k : ℕ) (p : G) :
    Continuous (fun a : Coeffs G => (decode a).row σ k p) := by
  apply continuous_pi
  intro i
  cases e : σ k <;> fin_cases i <;>
    simp [Flow.row,marks,e,decode] <;> fun_prop

theorem compact_record (x y : G) (σ : ℕ → Bool) (T : ℕ) : IsCompact (record x y σ T) := by
  have comp : IsCompact (box G) := isCompact_univ_pi fun _ => isCompact_univ_pi
    fun _ => isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply comp.inter_right
  have e : {a : Coeffs G | Sealed x y 1 σ T (decode a)} =
      ({a | (decode a).Div x y 1 T} ∩ {a | (decode a).Admits σ T} ∩
      {a | ∀ p, |(decode a).b 0 p| ≤ 1}) ∩ {a | ∀ p, (decode a).b T p = 0} := by
    ext a
    exact ⟨fun h => ⟨⟨⟨h.div,h.ok⟩,h.base⟩,h.top⟩,
      fun h => ⟨⟨h.1.1.1,h.1.1.2,h.1.2⟩,h.2⟩⟩
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · simp only [Flow.Div,Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun p => ?_
    simp only [decode,diff]
    apply isClosed_eq <;> fun_prop
  · simp only [Flow.Admits,Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun p =>
      PairGraph.compact_domain.isClosed.preimage (cont_row σ k p)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_le (by simp only [decode]; fun_prop) continuous_const
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_eq (by simp only [decode]; fun_prop) continuous_const

def recordOf (U : Flow G) (T : ℕ) : Coeffs G := fun k p =>
  (if k ≤ T then U.b k p else 0,if k < T then U.j k p else 0,if k < T then U.q k p else 0)

omit [AddCommGroup G] in
theorem record_bottom (U : Flow G) (T : ℕ) : (decode (recordOf U T)).b 0 = U.b 0 := by
  funext p
  simp [recordOf,decode]

omit [AddCommGroup G] in
theorem record_row {k : ℕ} (hk : k < T) (p : G) :
    (decode (recordOf U T)).row σ k p = U.row σ k p := by
  simp only [Flow.row,recordOf,decode,ite_eq_left hk,ite_eq_left (show k+1 ≤ T from hk)]

theorem Sealed.record (h : Sealed x y 1 σ T U) : recordOf U T ∈ Mesh.record x y σ T := by
  constructor
  · intro k _ p _
    have b (hk : k ≤ T) : |U.b k p| ≤ 1 := by
      cases k with
      | zero => exact h.base p
      | succ k => exact (h.ok.bounds hk p).1
    simp only [recordOf,Set.mem_prod,Set.mem_Icc]
    split_ifs with e z
    · have a := h.ok.bounds z p
      exact ⟨abs_le.mp ((b e).trans (by norm_num)),abs_le.mp a.2.1,
        abs_le.mp (a.2.2.trans (by norm_num))⟩
    · exact ⟨abs_le.mp ((b e).trans (by norm_num)),by norm_num⟩
    · omega
    norm_num
  refine ⟨⟨?_,?_,by rw [record_bottom]; exact h.base⟩,fun p => ?_⟩
  · intro k hk p
    simpa only [recordOf,decode,ite_eq_left hk,ite_eq_left hk.le,
      ite_eq_left (show k+1 ≤ T from hk),diff] using h.div k hk p
  · intro k hk p
    rw [record_row hk]
    exact h.ok k hk p
  simp [decode,recordOf,h.top]

end
end DiamondDimerizationEntropy.Mesh
