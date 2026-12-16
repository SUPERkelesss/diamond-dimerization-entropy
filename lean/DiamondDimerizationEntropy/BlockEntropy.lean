module

public import DiamondDimerizationEntropy.BlockPartition
@[expose] public section
namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

theorem strict_at_center {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ domain, ∀ j, δ * |a j - 1/4| ≤
      δ * ε + (bulkP 0 - entropy a) := by
  let A := domain ∩ {a : Tilt | ∃ i, ε ≤ |a i - 1/4|}
  have c : IsCompact A := by
    apply compact_domain.inter_right
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (by fun_prop)
  have g : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, δ ≤ bulkP 0 - entropy a := by
    by_cases h : A.Nonempty
    · obtain ⟨a,ha,u⟩ := c.exists_isMaxOn h (entropy_continuous.mono Set.inter_subset_left)
      refine ⟨bulkP 0 - entropy a,sub_pos.mpr ((entropy_max ha.1).lt_of_ne ?_),
        fun b hb => sub_le_sub_left (u hb) _⟩
      intro bad
      have e := center_contact ((contact_iff ha.1).mpr (by simp [bad,work]))
      obtain ⟨i,v⟩ := ha.2
      simp [e] at v
      exact p.not_ge v
    exact ⟨1,one_pos,fun a ha => (h ⟨a,ha⟩).elim⟩
  obtain ⟨δ,hδ,z⟩ := g
  refine ⟨δ,hδ,?_⟩
  intro a ha j
  rcases le_total |a j - 1/4| ε with h|h
  · exact (mul_le_mul_of_nonneg_left h hδ.le).trans
      (le_add_of_nonneg_right (sub_nonneg.mpr (entropy_max ha)))
  have s := z a ⟨ha,j,h⟩
  have k : |a j - 1/4| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(ha.1 j).1,(ha.1 j).2]
  exact (mul_le_of_le_one_right hδ.le k).trans (s.trans (le_add_of_nonneg_left (by positivity)))

theorem count_lower (m : ℕ) :
    vol m * bulkP 0 ≤ log (Fintype.card (Block m)) := by
  have e := half_rate (d:=m) (I:=Unit) () 0
  simpa [logBlock] using e

variable {Ω : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

namespace Partition
variable (B : Partition m d I)

theorem prices (X : Ω → Block m) (inj : Function.Injective X) (L : I → Cost d) :
    (∑ a, exp (separate L (values (B.one (X a))))) ≤ exp (∑ i, logBlock (L i)) := by
  rw [← SurfaceBlocks.product]
  classical
  have u : Function.Injective (fun a => B.one (X a)) := B.one_inj.comp inj
  rw [← sum_image (f := fun x : I → Block d => exp (separate L (values x))) (s:=univ) u.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)

theorem envelope [Nonempty Ω] (X : Ω → Block m) (inj : Function.Injective X)
    {η : ℝ} (size : GoodSize d η) :
    ∃ p : Ω → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      let F := ∑ a, p a • values (B.one (X a))
      SurfaceBlocks.Feasible F ∧
      log (Fintype.card Ω) ≤ ∑ i, vol d * (entropy (blockMean (F i)) + η) := by
  have q (x : Ω) : 0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 := by norm_num
  obtain ⟨p,hp,one,_,test⟩ := ensemble (fun a => values (B.one (X a))) 0
    (fun _ => 1) q (Z:=(Fintype.card Ω:ℝ)) (by simp) (by positivity)
  let F := ∑ a, p a • values (B.one (X a))
  have fe : SurfaceBlocks.Feasible F := averaged_feasible _ hp one
  refine ⟨p,hp,one,fe,?_⟩
  choose L hL using fun i => size (F i) (fe i)
  have a := test _ _ (B.prices X inj L)
  rw [separate_apply,LinearMap.zero_apply,add_zero] at a
  have b := sum_le_sum (s:=univ) (fun i _ => hL i)
  rw [sum_add_distrib] at b
  exact le_of_add_le_add_right (a.trans b)

theorem tight [Nonempty Ω] (X : Ω → Block m) (inj : Function.Injective X)
    {η : ℝ} (size : GoodSize d η) (lo : vol m * (bulkP 0 - η) ≤ log (Fintype.card Ω)) :
    ∃ p : Ω → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧
      let F := ∑ a, p a • values (B.one (X a))
      SurfaceBlocks.Feasible F ∧
      (∑ i, vol d * (bulkP 0 - entropy (blockMean (F i)))) ≤ vol m * (2*η) := by
  obtain ⟨p,hp,u,fe,h⟩ := B.envelope X inj size
  refine ⟨p,hp,u,fe,?_⟩
  have a := lo.trans h
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,B.volume] at a ⊢
  linarith only [a]

end Partition

end
end DiamondDimerizationEntropy.Blocks
