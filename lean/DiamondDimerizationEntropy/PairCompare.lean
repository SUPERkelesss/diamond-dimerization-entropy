module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairCompare.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairExterior
public import DiamondDimerizationEntropy.PairVisit
public import DiamondDimerizationEntropy.DartExchange
public import DiamondDimerizationEntropy.GridTotal

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Trail
noncomputable section
variable (D : Finset Cell) {q p : Double} {d a : Labels}
  (r : Routing diamond D q d) (s : Routing diamond D p a)

def late (r : Routing diamond D q d) (L n : ℕ) (x : Cell) : ℝ := by
  classical
  exact if ∃ t, L < t ∧ t < 2*n ∧ visits D r x t then 1 else 0

theorem late_nonneg (L n : ℕ) (x : Cell) : 0 ≤ late D r L n x := by
  unfold late; split <;> norm_num

theorem late_sum (a b n m : ℕ) (ab : a ≤ b) (h : 2*n ≤ b) (x : Cell) :
    late D r a n x + late D r b m x ≤ late D r a (max n m) x := by
  classical
  unfold late
  split
  next ht =>
    obtain ⟨t,ta,tn,tv⟩ := ht
    rw [ite_eq_right (by
      rintro ⟨u,ub,_,uv⟩
      have := Hit.unique tv uv
      omega),ite_eq_left ⟨t,ta,by omega,tv⟩]
    simp
  next nt =>
    split
    next hu =>
      obtain ⟨u,ub,um,uv⟩ := hu
      by_cases au : a < u
      · rw [ite_eq_left ⟨u,au,by omega,uv⟩]; simp
      omega
    split <;> norm_num

def traceFlux (r : Routing diamond D q d) (n : ℕ) (x : Cell) :=
  flux diamond D r n (x,3)

theorem mem_plane {o x : Cell} {R : ℕ} :
    x ∈ plane o R ↔ x ∈ cube o R ∧ x.2.2 = o.2.2 := by
  simp only [plane,box,mem_product,mem_Icc,mem_cube,abs_le]
  omega

theorem compare {o : Cell} {L n R : ℕ}
    (ext : Outside D r s o.2.2) (hn : 0 < n) (le : 2*L ≤ R) :
    planeTotal (traceFlux D r n) R o - planeTotal (traceFlux D s n) R o ≤
      (2*(R:ℝ)+1)^2 * (2*L/n) + 16*L*(2*(R:ℝ)+1) +
      (2*planeTotal (late D r L n) R o + planeTotal (PairGraph.defect D r n) R o +
        planeTotal (PairGraph.defect D s n) R o) := by
  let F := fun x => traceFlux D r n x - traceFlux D s n x
  let B := fun x => if x ∈ plane o (R-2*L) then (0:ℝ) else 2
  let b := fun x => B x + (2*late D r L n x + PairGraph.defect D r n x +
    PairGraph.defect D s n x)
  have bb (x : Cell) : 0 ≤ B x := by unfold B; split <;> norm_num
  have low (x : Cell) : 0 ≤ b x := by
    have l := late_nonneg D r L n x
    have v := bb x
    unfold b PairGraph.defect
    positivity
  have key : (∑ x ∈ plane o R, F x) ≤ (plane o R).card*(2*L/(n:ℝ)) +
      ∑ x ∈ plane o R, b x := by
    refine exchange _ _ _ (bridge D r L) (by positivity) (fun x _ => low x)
      (bridge_sym D r L) (bridge_unique D r L) ?_ ?_
    · rintro x hx y _ ⟨t,ht,hit,path⟩
      have xk := (mem_plane.mp hx).2
      have skyEq : Outside D r s x.2.2 := xk.symm ▸ ext
      have u := Hit.same (turn diamond D r) (turn diamond D s) (sky x.2.2)
        (fun i hi => (skyEq i hi).1) hit
      have a := early_le D r hn ht path
      rw [u] at path
      have c := early_le D s hn ht path
      unfold F traceFlux
      linarith only [(abs_le.mp a).2,(abs_le.mp c).1]
    intro x hx no
    have a : F x ≤ 2 := by
      unfold F traceFlux
      linarith only [(abs_le.mp (flux_bound diamond D r n (x,3))).2,
        (abs_le.mp (flux_bound diamond D s n (x,3))).1]
    have bc := bb x
    have lc := late_nonneg D r L n x
    have d1 : 0 ≤ PairGraph.defect D r n x := abs_nonneg _
    have d2 : 0 ≤ PairGraph.defect D s n x := abs_nonneg _
    unfold b
    by_cases xh : x ∈ plane o (R-2*L)
    · by_cases hit : ∃ t < 2*n, visits D r x t
      · obtain ⟨t,ht,tv⟩ := hit
        have hlt : L < t := by
          by_contra! ha
          obtain ⟨y,hy,v⟩ := bridge_inner D r le xh ha tv
          exact no y hy v
        have v : late D r L n x = 1 := ite_eq_left ⟨t,hlt,ht,tv⟩
        linarith only [a,bc,d1,d2,v]
      have ek : Outside D r s x.2.2 := (mem_plane.mp hx).2.symm ▸ ext
      exact le_trans (escape_le D r s ek (fun t ht v => hit ⟨t,ht,v⟩))
        (by linarith only [lc,bc])
    have v : B x = 2 := ite_eq_right xh
    linarith only [a,lc,d1,d2,v]
  have strip : ∑ x ∈ plane o R, B x ≤ 16*L*(2*(R:ℝ)+1) := by
    have sub : plane o (R-2*L) ⊆ plane o R := fun x hx =>
      mem_plane.mpr ⟨cube_mono o (by omega) (mem_plane.mp hx).1,(mem_plane.mp hx).2⟩
    rw [← sum_sdiff sub]
    have z : ∑ x ∈ plane o (R-2*L), B x = 0 :=
      sum_eq_zero (fun x hx => ite_eq_left hx)
    rw [z,add_zero,sum_congr rfl (g := fun _ => (2:ℝ))
      (fun x hx => show B x = 2 from ite_eq_right (mem_sdiff.mp hx).2),sum_const,
        nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
    simp only [card_plane,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_sub le]
    nlinarith
  simp only [F,b,card_plane,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat,sum_add_distrib,sum_sub_distrib,← mul_sum] at key
  unfold planeTotal
  linarith only [key,strip]

end

end DiamondDimerizationEntropy.PairGraph
