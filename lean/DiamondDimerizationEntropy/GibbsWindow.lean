module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsWindow.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsCoordinates
public import DiamondDimerizationEntropy.GibbsAverage

public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

theorem window_mean {N d : ℕ} (hn : d ≤ N) (X : Bits) (i : Fin 4) :
    |(∑ o ∈ cube 0 (N-d), empirical d (piece d o X) i) - totalAt (cube 0 N) i X| ≤
      vol N - vol (N-d) := by
  let F := fun x => flow X (x,i)
  let G := fun y : Cell => ∑ o ∈ cube 0 (N-d), F (o+y)
  have offset (y : Cell) (hy : y ∈ cube 0 d) :
      |G y - totalAt (cube 0 N) i X| ≤ vol N - vol (N-d) := by
    let A := (cube 0 (N-d)).image (fun o => o+y)
    have inj : Function.Injective (fun o : Cell => o+y) := fun _ _ h => add_right_cancel h
    have sub : A ⊆ cube 0 N := by
      intro p hp
      obtain ⟨o,ho,rfl⟩ := mem_image.mp hp
      apply cube_inside N d hn o ho
      simpa only [mem_cube,Prod.fst_add,Prod.snd_add,add_sub_cancel_left,
        Prod.fst_zero,Prod.snd_zero,sub_zero] using hy
    have eq : G y = ∑ p ∈ A, F p := by
      unfold A G
      rw [sum_image inj.injOn]
    rw [eq,abs_sub_comm]
    change |(∑ p ∈ cube 0 N, F p) - ∑ p ∈ A, F p| ≤ _
    rw [← sum_sdiff_eq_sub sub]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ))
      fun p _ => ?_).trans_eq ?_)
    · unfold F flow
      cases X (p,i) <;> simp
    · rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset sub,
        Nat.cast_sub (card_le_card sub),show A.card = (cube 0 (N-d)).card from
          card_image_of_injOn inj.injOn]
      rfl
  have eq : (∑ o ∈ cube 0 (N-d), empirical d (piece d o X) i) =
      (∑ y ∈ cube 0 d, G y) / vol d := by
    have e (o : Cell) : totalAt (cube 0 d) i (piece d o X) = ∑ y ∈ cube 0 d, F (o+y) :=
      sum_congr rfl fun y hy => by simp only [F,flow,piece_eq d o X hy]
    simp only [empirical,e,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
    rfl
  have hp := vol_pos d
  rw [eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have const : vol d * totalAt (cube 0 N) i X = ∑ _y ∈ cube 0 d, totalAt (cube 0 N) i X := by
    rw [sum_const,nsmul_eq_mul,vol]
  rw [const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum offset).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  rfl

end DiamondDimerizationEntropy.PairGraph
