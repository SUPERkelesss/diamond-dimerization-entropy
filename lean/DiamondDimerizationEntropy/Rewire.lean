module

public import DiamondDimerizationEntropy.RoutingSymmetry

/-!
A change of wiring is cheap if the original, fully wired measure has
equal occupation means at each pair of ends to be joined. Only the new
joins are priced. No complement symmetry of a dimer law is used.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Rewire
open ClosedIce OpenRouting Finset Replica Real
noncomputable section
variable {N C : Type} [Fintype N] [DecidableEq N] (e e' : Routing N)
    (D : Finset (Slot N))

abbrev Loose (e : Routing N) (D : Finset (Slot N)) := Filling e Dᶜ

def free (e : Routing N) (D : Finset (Slot N)) := D.image src ∪ D.image (dst ∘ e)

theorem free_matching : Matching src (dst ∘ e) (free e D) D :=
  { routing_matching e D with
    first := fun _ hp => mem_union_left _ (mem_image_of_mem _ hp)
    second := fun _ hp => mem_union_right _ (mem_image_of_mem _ hp) }

theorem exposed : ∀ p ∈ Dᶜ, src p ∉ free e D ∧ dst (e p) ∉ free e D := by
  intro p hp
  have h := routing_matching e (univ : Finset (Slot N))
  constructor
  · intro bad
    rcases mem_union.mp bad with a|a
    · obtain ⟨q,hq,eq⟩ := mem_image.mp a
      exact (mem_compl.mp hp) (h.inju (mem_univ _) (mem_univ _) eq ▸ hq)
    obtain ⟨q,_,eq⟩ := mem_image.mp a
    exact h.apart _ (mem_univ p) q (mem_univ _) eq.symm
  intro bad
  rcases mem_union.mp bad with a|a
  · obtain ⟨q,_,eq⟩ := mem_image.mp a
    exact h.apart q (mem_univ _) _ (mem_univ p) eq
  obtain ⟨q,hq,eq⟩ := mem_image.mp a
  exact (mem_compl.mp hp) (h.injv (mem_univ q) (mem_univ p) eq ▸ hq)

theorem finish (F : State N → ℝ) :
    (∑ x : Loose e D, F x.val * gate incoming src (dst ∘ e) D x.val) =
    ∑ x : Full e, F x.val := by
  have eq (x : Loose e D) : gate incoming src (dst ∘ e) D x.val =
      if Legal e univ x.val then 1 else 0 := by
    rw [linked_weight]
    refine if_congr ⟨fun h => ⟨x.property.1,fun p _ => ?_⟩,
      fun h p _ => h.2 p (mem_univ _)⟩ rfl rfl
    by_cases hp : p ∈ D
    · exact h p hp
    exact x.property.2 p (mem_compl.mpr hp)
  simp only [eq,mul_ite,mul_one,mul_zero,← sum_filter]
  symm
  refine sum_bij (fun x _ => forget (subset_univ _) x)
    (fun x _ => mem_filter.mpr ⟨mem_univ _,x.property⟩)
    (fun _ _ _ _ h => forget_inj _ h) ?_ (fun _ _ => rfl)
  exact fun x hx => ⟨⟨x.val,(mem_filter.mp hx).2⟩,mem_univ _,Subtype.ext rfl⟩

variable (agree : ∀ p ∉ D, e p = e' p)

def exposedOld (agree : ∀ p ∉ D, e p = e' p) (x : Full e) : Loose e' D :=
  ⟨x.val,x.property.1,fun p hp => by
    rw [Linked,← agree p (mem_compl.mp hp)]
    exact x.property.2 p (mem_univ _)⟩

include agree in
theorem expand {F : State N → ℝ} (h : ∀ x, 0 ≤ F x) :
    (∑ x : Full e, F x.val) ≤ ∑ x : Loose e' D, F x.val := by
  let a := exposedOld e e' D agree
  have inj : Function.Injective a := fun _ _ ha =>
    Subtype.ext (congrArg (fun x : Loose e' D => x.val) ha)
  change (∑ x, F (a x).val) ≤ _
  rw [← sum_image (f := fun x : Loose e' D => F x.val) (s := univ) inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => h x.val

theorem price_zero {key : Slot N → C} (h : Orbits e key)
    (eq : ∀ p, key (e.symm (e' p)) = key p) (t : Slot N → ℝ) :
    ∑ x : Full e, shift incoming src (dst ∘ e') D t x.val = 0 := by
  have term (x : Full e) (p : Slot N) :
      defect (incoming x.val (src p)) (incoming x.val ((dst ∘ e') p)) =
      ((bondMark e x (e.symm (e' p))).toNat : ℝ) - (bondMark e x p).toNat := by
    change defect (!(bondMark e x p)) (mark x.val (dst (e' p))) = _
    rw [at_target]
    cases bondMark e x p <;> simp [defect]
  simp only [shift,term]
  rw [sum_comm]
  exact sum_eq_zero fun p _ => by rw [← mul_sum,sum_sub_distrib,h.equal _ _ (eq p),sub_self,mul_zero]

include agree in
theorem count_le {key : Slot N → C} (h : Orbits e key)
    (eq : ∀ p, key (e.symm (e' p)) = key p) :
    ((network e).count : ℝ) ≤ 2^D.card * ((network e').count : ℝ) := by
  let z := ((network e).count : ℝ)
  have low (t : Slot N → ℝ) :
      z ≤ ∑ x : Loose e' D, (1:ℝ) * exp (shift incoming src (dst ∘ e') D t x.val) := by
    simp only [one_mul]
    refine le_trans ?_ (expand e e' D agree
      (F := fun y => exp (shift incoming src (dst ∘ e') D t y)) (fun _ => (exp_pos _).le))
    have u := sum_le_sum (s := univ) (fun (x : Full e) _ =>
      add_one_le_exp (shift incoming src (dst ∘ e') D t x.val))
    simpa only [sum_add_distrib,price_zero e e' D h eq,zero_add,sum_const,
      card_univ,card_full,nsmul_eq_mul,mul_one] using u
  have bound := (free_matching e' D).dual (positive e' Dᶜ (exposed e' D))
    (fun _ => zero_le_one) low
  have close := finish e' D (fun _ => 1)
  rw [sum_const,card_univ,card_full,nsmul_eq_mul,mul_one] at close
  rw [← close]
  exact bound

include agree in
theorem log_le {key : Slot N → C} (h : Orbits e key)
    (eq : ∀ p, key (e.symm (e' p)) = key p) :
    log (network e).count - log (network e').count ≤ D.card * log 2 := by
  have hp := log_le_log (Nat.cast_pos.mpr (ClosedIce.count_pos e)) (count_le e e' D agree h eq)
  rw [log_mul (by positivity) (Nat.cast_pos.mpr (ClosedIce.count_pos e')).ne',log_pow] at hp
  exact sub_le_iff_le_add.mpr hp

include agree in
theorem log_bound {key : Slot N → C} (h : Orbits e key) (k : Orbits e' key)
    (eq : ∀ p, key (e.symm (e' p)) = key p) :
    |log (network e).count - log (network e').count| ≤ D.card * log 2 := by
  refine abs_sub_le_iff.mpr ⟨log_le e e' D agree h eq,
    log_le e' e D (fun p hp => (agree p hp).symm) k ?_⟩
  intro p
  simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using (eq (e'.symm (e p))).symm

end
end DiamondDimerizationEntropy.Rewire
