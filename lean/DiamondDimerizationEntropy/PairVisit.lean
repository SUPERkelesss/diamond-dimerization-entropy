module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairVisit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairSky
public import DiamondDimerizationEntropy.DartReturn
public import DiamondDimerizationEntropy.GridSlab

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section

variable (D : Finset Cell) {q : Double} {d : Labels} (r : Routing diamond D q d)

def visits (r : Routing diamond D q d) (x : Cell) (t : ℕ) :=
  Trail.Hit (turn diamond D r) (sky x.2.2) (upDart x) t

def bridge (r : Routing diamond D q d) (L : ℕ) (x y : Cell) :=
  ∃ t ≤ L, visits D r x t ∧ rev (((turn diamond D r)^t) (upDart x)) = upDart y

private theorem base_cross (x : Cell) :
    sky x.2.2 (upDart x) ∧ ¬sky x.2.2 (rev (upDart x)) :=
  (cross_iff _ _).mpr ⟨rfl,rfl⟩

include r

private theorem hit_cross {x : Cell} {t : ℕ} (h : visits D r x t) :
    let y := rev (((turn diamond D r)^t) (upDart x))
    y = upDart y.1.1 ∧ y.1.1.2.2 = x.2.2 := by
  apply (cross_iff x.2.2 _).mp
  refine ⟨?_,by rw [rev_rev]; exact h.2⟩
  cases t with
  | zero => exact (h.2 (base_cross x).1).elim
  | succ t =>
    rw [pow_succ',Equiv.Perm.mul_apply,sky_turn]
    exact h.1 t t.lt_succ_self

theorem bridge_sym (L : ℕ) (x y : Cell) : bridge D r L x y → bridge D r L y x := by
  rintro ⟨t,ht,h,e⟩
  have he := hit_cross D r h
  dsimp only at he
  rw [e] at he
  have eq : y.2.2 = x.2.2 := he.2
  refine ⟨t,ht,?_,?_⟩
  · unfold visits
    rw [eq,← e]
    exact Trail.Hit.back _ _ rev (reverse_turn diamond D r) (sky_turn D r x.2.2) h
      (base_cross x).2
  · rw [← e, reverse_pow,rev_rev]

theorem bridge_unique (L : ℕ) (x y z : Cell) :
    bridge D r L x y → bridge D r L x z → y = z := by
  rintro ⟨t,_,h,e⟩ ⟨s,_,g,f⟩
  obtain rfl := Trail.Hit.unique h g
  exact congrArg (fun u : Dart => u.1.1) (e.symm.trans f)

theorem bridge_inner {o : Cell} {R L : ℕ} {x : Cell} {t : ℕ}
    (le : 2*L ≤ R) (hx : x ∈ plane o (R-2*L)) (ht : t ≤ L) (h : visits D r x t) :
    ∃ y ∈ plane o R, bridge D r L x y := by
  let y := (rev (((turn diamond D r)^t) (upDart x))).1.1
  have hy : y ∈ cube x (2*t) := pow_near D r t (upDart x)
  have eq : y.2.2 = x.2.2 := (hit_cross D r h).2
  refine ⟨y,?_,t,ht,h,(hit_cross D r h).1⟩
  rw [mem_cube] at hy
  simp only [plane,box,mem_product,mem_Icc,abs_le] at hx hy ⊢
  omega

end
end DiamondDimerizationEntropy.PairGraph
