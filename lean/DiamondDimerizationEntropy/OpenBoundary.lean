module

/- Adapted from ice-residual-entropy/lean/IceEntropy/OpenBoundary.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.OpenAction

/-! Bounding the loss by the volume of the one-cell rim, uniformly
in the exterior graph, the arrangement and the surface potential. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenRouting
open Finset Grid3 PairGraph SurfaceBlocks ClosedIce Real Filter Topology
open GridIce (diamond)
noncomputable section

def rim (d : ℕ) := cube 0 d \ cube 0 (d-1)

def rimFrac (d : ℕ) := 8 * ((rim d).card : ℝ) / vol d * log 2

theorem rim_limit : Tendsto rimFrac atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (small_collar 1)).const_mul
    8).mul_const (log 2)
  rw [sub_self,mul_zero,zero_mul] at h
  refine h.congr' (.of_forall fun d => ?_)
  have sub := cube_mono 0 (Nat.sub_le d 1)
  rw [rimFrac,rim,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  change 8 * (1 - vol (d-1) / vol d) * log 2 =
    8 * (vol d - vol (d-1)) / vol d * log 2
  have nz := (vol_pos d).ne'
  field_simp

namespace Packing
variable {N I : Type} {r : Routing N} {w : Finset (Slot N)} {d : ℕ}
  (P : Packing d I r w)

def rimSlot (p : I × ↥(rim d) × Fin 4) : Slot N :=
  (P.loc (p.1,⟨p.2.1.val,(mem_sdiff.mp p.2.1.property).1⟩),P.port p.2.2)

theorem out_inner (hd : 0 < d) (i : I) (x : Tile d) (j : Fin 4)
    (hx : x.val ∈ cube 0 (d-1)) :
    P.Inner (P.loc (i,x),P.port j) := by
  have h := cube_step hx (GridIce.dst_mem diamond j _)
  rw [Nat.sub_add_cancel hd] at h
  exact ⟨i,x,⟨_,h⟩,j,rfl,rfl⟩

theorem in_inner (hd : 0 < d) (i : I) (x : Tile d) (j : Fin 4)
    (hx : x.val ∈ cube 0 (d-1)) :
    P.Inner (r.symm (P.loc (i,x),P.port j)) := by
  have h := cube_step hx (GridIce.src_mem diamond j _)
  rw [Nat.sub_add_cancel hd] at h
  let y : Tile d := ⟨_,h⟩
  have e : GridIce.dst diamond j y.val = x.val := GridIce.dst_src _ _ _
  exact ⟨i,y,x,j,e,r.symm_apply_eq.mpr (P.bond i y x j e).2.symm⟩

variable [Fintype N] [DecidableEq N] [Fintype I]

omit [Fintype N] in
theorem cut_sub (hd : 0 < d) :
    P.cut ⊆ univ.image P.rimSlot ∪ (univ.image P.rimSlot).image r.symm := by
  intro p hp
  have no : ¬P.Inner p ∧ ¬P.Outer p :=
    not_or.mp (fun h => (mem_sdiff.mp hp).2
      ((P.mem_kept _).mpr ⟨(mem_sdiff.mp hp).1,h⟩))
  by_cases h : P.Inside p.1
  · obtain ⟨⟨i,x⟩,hx⟩ := h
    obtain ⟨j,hj⟩ := P.port.surjective p.2
    have eq : (P.loc (i,x),P.port j) = p := Prod.ext hx hj
    have hr : x.val ∈ rim d := mem_sdiff.mpr
      ⟨x.property,fun t => no.1 (eq ▸ P.out_inner hd i x j t)⟩
    exact mem_union_left _ (mem_image.mpr ⟨(i,⟨_,hr⟩,j),mem_univ _,eq⟩)
  have k : P.Inside (r p).1 := Classical.byContradiction fun s => no.2 ⟨h,s⟩
  obtain ⟨⟨i,x⟩,hx⟩ := k
  obtain ⟨j,hj⟩ := P.port.surjective (r p).2
  have eq : (P.loc (i,x),P.port j) = r p := Prod.ext hx hj
  have hr : x.val ∈ rim d := mem_sdiff.mpr ⟨x.property,fun t => no.1
    (by simpa only [eq,Equiv.symm_apply_apply] using P.in_inner hd i x j t)⟩
  exact mem_union_right _ (mem_image.mpr ⟨r p,mem_image.mpr
    ⟨(i,⟨_,hr⟩,j),mem_univ _,eq⟩,r.symm_apply_apply _⟩)

omit [Fintype N] in
theorem cut_size (hd : 0 < d) :
    P.cut.card ≤ Fintype.card I * (8 * (rim d).card) := by
  have h := (card_le_card (P.cut_sub hd)).trans (card_union_le _ _)
  refine h.trans ((Nat.add_le_add card_image_le (card_image_le.trans card_image_le)).trans ?_)
  simp only [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  exact le_of_eq (by ring)

theorem error_le [Covered P] (hd : 0 < d) (ε : ℝ) :
    P.assembly.error ε ≤ Fintype.card I * vol d * (rimFrac d + ε) := by
  have h : (P.cut.card : ℝ) ≤ Fintype.card I * (8*((rim d).card:ℝ)) := by
    exact_mod_cast P.cut_size hd
  have z := mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  change P.cut.card * log 2 + (∑ _i : I, vol d * ε) ≤ _
  rw [sum_const,card_univ,nsmul_eq_mul,rimFrac,mul_add]
  have eq : (Fintype.card I:ℝ) * vol d * (8 * ((rim d).card:ℝ) / vol d * log 2) =
      Fintype.card I * (8*((rim d).card:ℝ)) * log 2 := by
    have hn := (vol_pos d).ne'
    field_simp
  rw [eq,mul_assoc (Fintype.card I:ℝ) (vol d)]
  exact add_le_add z le_rfl

end Packing
end
end DiamondDimerizationEntropy.OpenRouting
