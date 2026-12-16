module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyCyclic.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyLine

public section
namespace DiamondDimerizationEntropy.Honey
variable {n : ℕ} [NeZero n]

private theorem incoming (S : Mask n) (X : Choices n) (ok : ∀ i, X i = true → i ∈ S)
    (j : Fin n) : j ∈ dest X '' (S : Set (Fin n)) ↔
      (j ∈ S ∧ X j = false) ∨ X (j-1) = true := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases e : X i
    · exact .inl (by simpa [dest,e] using hi)
    · exact .inr (by simp [dest,e])
  · rintro (⟨hj,hx⟩|hx)
    · exact ⟨j,hj,by simp [dest,hx]⟩
    · exact ⟨j-1,ok _ hx,by simp [dest,hx]⟩

private theorem collision (S : Mask n) (X : Choices n) (ok : ∀ i, X i = true → i ∈ S) :
    Set.InjOn (dest X) ↑S ↔ ∀ j, j ∈ S → X j = false → X (j-1) = false := by
  constructor
  · intro inj j hj hx
    cases e : X (j-1)
    · rfl
    · have eq : j-1 = j := inj (ok _ e) hj (by simp [dest,e,hx])
      rw [eq,hx] at e
      contradiction
  · intro no i hi j hj eq
    cases a : X i <;> cases b : X j <;> simp [dest,a,b] at eq
    · exact eq
    · subst i
      have bad := no _ hi a
      simp [b] at bad
    · subst j
      have bad := no _ hj b
      simp [a] at bad
    · exact eq

private theorem balance (S T : Mask n) (X : Choices n) (j : Fin n) :
    amount (pick S j) (X j) (X (j-1)) = (pick T j).toNat ↔
    (j ∈ S → X j = false → X (j-1) = false) ∧
    (((j ∈ S ∧ X j = false) ∨ X (j-1) = true) ↔ j ∈ T) := by
  by_cases s : j ∈ S <;> by_cases t : j ∈ T <;>
    cases X j <;> cases X (j-1) <;> simp [amount,pick,s,t]

theorem cyclic_iff (S T : Mask n) (X : Choices n) :
    cyclic S T X ↔ (∀ i, X i = true → i ∈ S) ∧ Set.BijOn (dest X) ↑S ↑T := by
  unfold cyclic
  refine and_congr_right fun ok => ?_
  simp only [balance,forall_and]
  rw [← collision S X ok]
  constructor
  · rintro ⟨inj,hit⟩
    have eq : dest X '' (S : Set (Fin n)) = ↑T :=
      Set.ext fun j => (incoming S X ok j).trans (hit j)
    exact ⟨fun i hi => eq ▸ Set.mem_image_of_mem _ hi,inj,eq.ge⟩
  · intro bij
    exact ⟨bij.injOn,fun j => (incoming S X ok j).symm.trans (Set.ext_iff.mp bij.image_eq j)⟩

end DiamondDimerizationEntropy.Honey
