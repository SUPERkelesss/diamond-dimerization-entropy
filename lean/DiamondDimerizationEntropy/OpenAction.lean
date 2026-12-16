module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenAction.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenCoordinates

/-! The activity of a packing is the original open-graph activity.
No independence is assumed between the two sets of exposed marks. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Grid3 ColorVertex ClosedIce Finset SurfaceBlocks Real Replica
open scoped Classical
noncomputable section
variable {N I : Type} {r : Routing N} {w : Finset (Slot N)} {d : ℕ}

def Exposed (r : Routing N) (w : Finset (Slot N)) (t : Finset (Port N)) :=
  ∀ p ∈ w, src p ∉ t ∧ dst (r p) ∉ t

def reward (t : Finset (Port N)) (g : Port N → ℝ) (x : State N) :=
  ∑ k ∈ t, g k * ((mark x k).toNat : ℝ)

variable [Fintype N] [DecidableEq N]

def count (r : Routing N) (w : Finset (Slot N)) (f : State N → ℝ) :=
  ∑ x : Filling r w, f x.val

def raw (r : Routing N) (w : Finset (Slot N)) (t : Finset (Port N)) (g : Port N → ℝ) :=
  count r w (fun x => exp (reward t g x))

def action (r : Routing N) (w : Finset (Slot N)) (t : Finset (Port N)) (g : Port N → ℝ) :=
  log (raw r w t g) - log (raw r w t 0) - ∑ k ∈ t, g k * (1/4)

theorem raw_pos (r : Routing N) (w : Finset (Slot N)) (t : Finset (Port N)) (g : Port N → ℝ) :
    0 < raw r w t g := sum_pos (fun _ _ => exp_pos _) univ_nonempty

namespace Packing
variable (P : Packing d I r w)

theorem count_cut (f : State N → ℝ) :
    count r w f = ∑ x : Filling r P.kept, f x.val *
      gate incoming src (dst ∘ r) P.cut x.val := by
  have sub : P.kept ⊆ w := filter_subset _ _
  have eq (x : Filling r P.kept) : gate incoming src (dst ∘ r) P.cut x.val =
      if Legal r w x.val then 1 else 0 := by
    rw [linked_weight]
    have h : (∀ p ∈ P.cut, mark x.val (src p) = mark x.val (dst (r p))) ↔
        Legal r w x.val := by
      refine ⟨fun h => ⟨x.property.1,fun p hp => ?_⟩,fun h p hp => h.2 p (mem_sdiff.mp hp).1⟩
      by_cases k : p ∈ P.kept
      · exact x.property.2 p k
      exact h p (mem_sdiff.mpr ⟨hp,k⟩)
    exact if_congr h rfl rfl
  simp only [eq,mul_ite,mul_one,mul_zero,← sum_filter]
  unfold count
  let e : Filling r w → Filling r P.kept := fun x =>
    ⟨x.val,x.property.1,fun p hp => x.property.2 p (sub hp)⟩
  refine sum_bij (fun x _ => e x) (fun x _ =>
    mem_filter.mpr ⟨mem_univ _,x.property⟩) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ h => Subtype.ext (congrArg (fun z : Filling r P.kept => z.val) h)
  exact fun x hx => ⟨⟨x.val,(mem_filter.mp hx).2⟩,mem_univ _,Subtype.ext rfl⟩

def score (t : Finset (Port N)) (g : Port N → ℝ) : Score d I :=
  ∑ k ∈ t, g k • P.coord k

omit [Fintype N] [DecidableEq N] in
theorem score_apply (t : Finset (Port N)) (g : Port N → ℝ) (F : Fields d I) :
    P.score t g F = ∑ k ∈ t, g k * P.coord k F := by
  simp only [score,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable {t : Finset (Port N)} (inside : ∀ k ∈ t, P.Inside k.1.1)

omit [Fintype N] [DecidableEq N] in
include inside in
theorem score_half (g : Port N → ℝ) :
    P.score t g (half d I) = ∑ k ∈ t, g k * (1/4) := by
  rw [score_apply]
  refine sum_congr rfl fun k hk => ?_
  have h := inside k hk
  rw [coord,dite_eq_left h]
  rfl

omit [Fintype N] [DecidableEq N] in
include inside in
theorem reward_eq (g : Port N → ℝ) (x : Sample d I P.Exterior) :
    P.score t g (values x.2) = reward t g (P.assemble x).val := by
  rw [score_apply,reward]
  refine sum_congr rfl fun k hk => congrArg (g k * ·) ?_
  have h := inside k hk
  have half : P.coord k (SurfaceBlocks.half d I) = 1/4 := by
    rw [coord,dite_eq_left h]
    rfl
  have e := P.split_mark k x
  rw [P.extra_in _ h,add_zero,map_sub,half,centered] at e
  linarith only [e]

variable [Fintype I] [DecidableEq I] [Covered P]

include inside in
theorem raw_eq (g : Port N → ℝ) :
    raw r w t g = P.assembly.Z (P.score t g) := by
  rw [raw,P.count_cut,← Equiv.sum_comp P.equivalence]
  refine sum_congr rfl fun x _ => ?_
  rw [Assembly.amp,P.reward_eq inside]
  rfl

include inside in
theorem action_eq (g : Port N → ℝ) :
    action r w t g = P.assembly.value (P.score t g) - P.score t g (half d I) := by
  rw [action,P.raw_eq inside,P.raw_eq inside,show P.score t 0 = 0 by simp [score],
    P.score_half inside]
  rfl

omit [Fintype I] [DecidableEq I] [P.Covered] in
theorem free_unwired : Exposed r P.kept P.free :=
  fun _ hp => ⟨fun h => (mem_sdiff.mp h).2 (mem_union_left _ (mem_image_of_mem src hp)),
    fun h => (mem_sdiff.mp h).2 (mem_union_right _ (mem_image_of_mem (dst ∘ r) hp))⟩

theorem certified_zero : P.assembly.cert 0 := by
  have v := (positive r P.kept P.free_unwired).pull P.equivalence
  change Positive (fun x => incoming (P.assemble x).val) (Assembly.amp (0 : Score d I)) P.free
  rw [show Assembly.amp (0 : Score d I) = (fun _ : Sample d I P.Exterior => 1) by
    funext x; rw [Assembly.amp,LinearMap.zero_apply,exp_zero]]
  exact v

include inside in
theorem certified (ex : Exposed r w t) (g : Port N → ℝ) :
    P.assembly.cert (P.score t g) := by
  have sub : t ⊆ P.free := by
    intro k hk
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_union.mp h with a|a
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      exact (ex p ((P.mem_kept _).mp hp).1).1 hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp a
    exact (ex p ((P.mem_kept _).mp hp).1).2 hk
  let f := fun k : Port N => fun b : Bool => g k * ((if k.1.2 then b else !b).toNat : ℝ)
  have q := (positive r P.kept P.free_unwired).pull P.equivalence
  change Positive (fun x => incoming (P.assemble x).val)
    (Assembly.amp (P.score t g)) P.free
  change Positive (fun x => incoming (P.assemble x).val) (fun _ => 1) P.free at q
  refine Eq.mp (congrArg (fun T => Positive (fun x => incoming (P.assemble x).val) T P.free)
      (show _ = Assembly.amp (P.score t g) from ?_)) (q.exponential f sub)
  funext x
  symm
  rw [Assembly.amp,P.reward_eq inside,one_mul]
  apply congrArg exp
  refine sum_congr rfl fun k _ => ?_
  cases h : k.1.2 <;> simp [incoming,h,f]

end Packing
end
end DiamondDimerizationEntropy.OpenRouting
