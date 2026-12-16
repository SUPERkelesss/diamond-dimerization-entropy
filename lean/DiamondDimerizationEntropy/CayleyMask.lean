module

public import DiamondDimerizationEntropy.OpenCount
public import DiamondDimerizationEntropy.Rewire
/-! The simple Cayley graph matching bound in the two-ended port representation. -/
@[expose] public section
namespace DiamondDimerizationEntropy.CayleyCut
open OpenRouting Rewire ClosedIce Finset Dimer
open scoped Classical
noncomputable section
variable {N : Type} [Fintype N] [DecidableEq N] [AddCommGroup N]
    {r : Routing N} {v : Fin 4 → N} {S : Finset (Slot N)}

structure Simple (r : Routing N) (v : Fin 4 → N) : Prop where
  distinct : Function.Injective v
  route : ∀ i k, r (i,k) = (i + v k,k)
  zero : ∃ k, v k = 0

def G (v : Fin 4 → N) := cayley (univ.image v)

omit [Fintype N] in
theorem adjacent (i j : N) : G v i j ↔ ∃ k, j = i + v k := by
  simp only [G,cayley,mem_image,mem_univ,true_and]
  exact exists_congr fun k => by rw [eq_comm,sub_eq_iff_eq_add,add_comm]

omit [Fintype N] in
theorem Simple.loop (h : Simple r v) (i : N) : G v i i := by
  obtain ⟨k,hk⟩ := h.zero
  exact (adjacent i i).mpr ⟨k,by simp [hk]⟩

theorem Simple.count_pos (h : Simple r v) : 0 < D (G v) ∅ ∅ := by
  apply card_pos.mpr
  exact ⟨fun i j => i = j,mem_fillings.mpr
    ⟨by rintro i _ rfl; exact h.loop i,by
      intro i; simp only [row,notMem_empty,ite_false]; rw [sum_eq_single i]; · simp
      · exact fun j _ e => ite_eq_right (Ne.symm e)
      · simp,by
      intro j; simp only [col,notMem_empty,ite_false]; rw [sum_eq_single j]; · simp
      · exact fun i _ e => ite_eq_right e
      · simp⟩⟩

omit [AddCommGroup N] in
theorem reduce_sum {f : Fin 4 → N} (inj : Function.Injective f) (P : N → Prop)
    (h : ∀ j, P j → ∃ k, j = f k) :
    (∑ j, if P j then 1 else (0:ℕ)) = ∑ k, if P (f k) then 1 else 0 := by
  rw [← sum_subset (subset_univ (univ.image f)) (fun j _ hj =>
    ite_eq_right (show ¬P j from fun h' => by
      obtain ⟨k,rfl⟩ := h j h'
      exact hj (mem_image_of_mem _ (mem_univ _)))),sum_image inj.injOn]

theorem Simple.by_row (h : Simple r v) {M : Mask N} (sub : ∀ i j, M i j → G v i j)
    (i : N) : row M i = ∑ k, if M i (i + v k) then 1 else 0 :=
  reduce_sum (f:=fun k => i + v k) (fun _ _ e => h.distinct (add_left_cancel e))
    (M i) (fun j e => (adjacent i j).mp (sub _ _ e))

theorem Simple.by_col (h : Simple r v) {M : Mask N} (sub : ∀ i j, M i j → G v i j)
    (j : N) : col M j = ∑ k, if M (j - v k) j then 1 else 0 := by
  refine reduce_sum (f:=fun k => j - v k)
    (fun _ _ e => h.distinct (sub_right_injective e)) (fun i => M i j) ?_
  intro i e
  obtain ⟨k,rfl⟩ := (adjacent i j).mp (sub _ _ e)
  exact ⟨k,(add_sub_cancel_right _ _).symm⟩

def realize (v : Fin 4 → N) (M : Mask N) : State N := fun a k =>
  if a.2 then decide (M (a.1 - v k) a.1) else decide (M a.1 (a.1 + v k))

theorem Simple.closed (h : Simple r v) {M : Mask N} (e : Dimer.Legal (G v) M ∅ ∅) :
    OpenRouting.Legal r univ (realize v M) := by
  constructor
  · rintro ⟨i,t⟩
    cases t
    · have a := e.rows i
      rw [h.by_row e.sub] at a
      simpa [PairGraph.total,realize,Bool.toNat] using a
    have a := e.cols i
    rw [h.by_col e.sub] at a
    simpa [PairGraph.total,realize,Bool.toNat] using a
  rintro ⟨i,k⟩ _
  simp [Linked,h.route,mark,src,dst,realize]
  apply Bool.eq_iff_iff.mpr; simp
  exact decide_eq_true_iff

theorem Simple.closed_le (h : Simple r v) : D (G v) ∅ ∅ ≤ Fintype.card (Full r) := by
  let u (M) (hM : M ∈ fillings (G v) ∅ ∅) : Full r := ⟨realize v M,h.closed (mem_fillings.mp hM)⟩
  rw [← card_univ]
  refine card_le_card_of_injOn (fun M => if hM : M ∈ fillings (G v) ∅ ∅ then u M hM
      else u _ (card_pos.mp h.count_pos).choose_spec) (fun _ _ => mem_univ _) ?_
  intro M hM A hA g
  have m : M ∈ fillings (G v) ∅ ∅ := hM
  have a : A ∈ fillings (G v) ∅ ∅ := hA
  simp only [dite_eq_left m,dite_eq_left a] at g
  funext i j
  by_cases ok : G v i j
  · obtain ⟨k,rfl⟩ := (adjacent i j).mp ok
    have d := congrArg (fun x : Full r => x.val (i,false) k) g
    change decide (M i (i + v k)) = decide (A i (i + v k)) at d
    exact propext (by simpa using congrArg (· = true) d)
  exact propext (iff_of_false (fun e => ok ((mem_fillings.mp m).sub i j e))
    (fun e => ok ((mem_fillings.mp a).sub i j e)))

end
end DiamondDimerizationEntropy.CayleyCut
