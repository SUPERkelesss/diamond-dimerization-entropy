module

/- Adapted from ice-residual-entropy/lean/IceEntropy/BinetFock.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.BinetCompound

@[expose] public section
namespace DiamondDimerizationEntropy.Minors
open Finset
variable {ι : Type} [LinearOrder ι]

noncomputable def lift (A : Matrix ι ι ℂ) : Matrix (Finset ι) (Finset ι) ℂ :=
  Matrix.of fun s t => if h : t.card = s.card then compound s.card A ⟨s,rfl⟩ ⟨t,h⟩ else 0

theorem lift_eq (A : Matrix ι ι ℂ) {k : ℕ} (s t : Pick ι k) :
    lift A s.val t.val = compound k A s t := by
  obtain ⟨s,rfl⟩ := s
  rw [lift,Matrix.of_apply,dite_eq_left t.property]

theorem lift_off (A : Matrix ι ι ℂ) (s t : Finset ι) (h : t.card ≠ s.card) :
    lift A s t = 0 := by
  rw [lift,Matrix.of_apply,dite_eq_right h]

variable [Fintype ι]

theorem lift_mul (A B : Matrix ι ι ℂ) : lift (A*B) = lift A * lift B := by
  ext s t
  rw [Matrix.mul_apply]
  by_cases h : t.card = s.card
  · let S : Pick ι s.card := ⟨s,rfl⟩
    let T : Pick ι s.card := ⟨t,h⟩
    change lift (A*B) S.val T.val = _
    rw [lift_eq,compound_mul,Matrix.mul_apply]
    let U := univ.filter (fun u : Finset ι => u.card = s.card)
    trans ∑ u ∈ U, lift A s u * lift B u t
    · refine sum_bij (fun u _ => u.val) (fun u _ => mem_filter.mpr ⟨mem_univ _,u.property⟩)
        (fun _ _ _ _ e => Subtype.ext e) ?_ ?_
      · exact fun u hu => ⟨⟨u,(mem_filter.mp hu).2⟩,mem_univ _,rfl⟩
      · intro u _
        rw [← lift_eq,← lift_eq]
    · refine sum_subset (subset_univ _) fun u hu hn => ?_
      rw [lift_off A s u (fun e => hn (mem_filter.mpr ⟨hu,e⟩)),zero_mul]
  · rw [lift_off _ _ _ h]
    symm
    refine sum_eq_zero fun u _ => ?_
    by_cases e : u.card = s.card
    · rw [lift_off B u t (fun f => h (f.trans e)),mul_zero]
    · rw [lift_off A s u e,zero_mul]

end DiamondDimerizationEntropy.Minors
