module

public import DiamondDimerizationEntropy.GibbsStrict

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset
noncomputable section

/-- Permuting the four bonds fixes the unique maximizing current. -/
theorem center_contact {a : Tilt} (ha : a ∈ contacts 0) : a = fun _ => 1/4 := by
  funext i
  have hi (j : Fin 4) : a j = a i := by
    have h := swap_contact j i ha
    have l : (0 : Tilt) ∘ Equiv.swap j i = 0 := by funext k; rfl
    rw [l] at h
    simpa using congrFun (contact_unique ha h) j
  have e := ha.1.2
  rw [Fin.sum_univ_four,hi 0,hi 1,hi 2,hi 3] at e
  linarith

theorem entropy_center : entropy (fun _ => 1/4) = bulkP 0 := by
  obtain ⟨a,ha⟩ := contact_exists 0
  simpa [work,center_contact ha] using (contact_iff ha.1).mp ha

end
end DiamondDimerizationEntropy.PairGraph
