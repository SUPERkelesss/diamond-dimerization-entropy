module

public import DiamondDimerizationEntropy.CubeChart

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting ClosedIce CayleyCut
open scoped Classical
variable {N : Type} [Fintype N] [DecidableEq N] {r : Routing N}
namespace Chart
variable (C : Chart r m)

omit [Fintype N] in
theorem toInside (p : Slot N) (hp : p ∉ C.boundary)
    (h : (r p).1 ∈ C.insideSet) : p.1 ∈ C.insideSet := by
  obtain ⟨⟨i,k⟩,rfl⟩ := r.symm.surjective p
  rw [Equiv.apply_symm_apply] at h
  obtain ⟨x,y,z,rfl⟩ : ∃ x y z, C.atPt x y z = i := h
  obtain ⟨k,rfl⟩ := link.surjective k
  fin_cases k
  · change (r.symm (C.atPt x y z,link 0)).1 ∈ C.insideSet
    rw [r.symm_apply_eq.mpr (C.stay x y z).symm]
    exact ⟨x,y,z,rfl⟩
  · cases x using Fin.cases with
    | zero => exact (hp (mem_image_of_mem C.sidePort (mem_univ (3,y,z)))).elim
    | succ x =>
      change (r.symm (C.atPt x.succ y z,link 1)).1 ∈ C.insideSet
      rw [r.symm_apply_eq.mpr (C.east x y z).symm]
      exact ⟨x.castSucc,y,z,rfl⟩
  · cases y using Fin.cases with
    | zero => exact (hp (mem_image_of_mem C.sidePort (mem_univ (4,x,z)))).elim
    | succ y =>
      change (r.symm (C.atPt x y.succ z,link 2)).1 ∈ C.insideSet
      rw [r.symm_apply_eq.mpr (C.north x y z).symm]
      exact ⟨x,y.castSucc,z,rfl⟩
  · cases z using Fin.cases with
    | zero => exact (hp (mem_image_of_mem C.sidePort (mem_univ (5,x,y)))).elim
    | succ z =>
      change (r.symm (C.atPt x y z.succ,link 3)).1 ∈ C.insideSet
      rw [r.symm_apply_eq.mpr (C.up x y z).symm]
      exact ⟨x,y,z.castSucc,rfl⟩

def region : Region r (Block m) where
  inSet := C.insideSet
  cut := C.boundary
  get := C.get
  data := C.data
  recover a b h := by
    apply bit_inj
    funext x y z t k
    rw [← C.data_bit,← C.data_bit,h _ ⟨x,y,z,rfl⟩ t]
  same a i hi t := by
    obtain ⟨x,y,z,rfl⟩ := hi
    funext k
    obtain ⟨j,rfl⟩ := link.surjective k
    rw [C.data_bit,bit_get]; rfl
  one a i hi t := by
    obtain ⟨x,y,z,rfl⟩ := hi
    unfold total
    rw [← Equiv.sum_comp link]
    simp only [C.data_bit]
    exact (inside a).total_one x y z t
  cross p hp := ⟨fun h => (C.fromInside (Classical.ofNonempty) p hp h).1,C.toInside p hp⟩
  wire a p hp h := (C.fromInside a p hp h).2

variable [AddCommGroup N] {v : Fin 4 → N}

theorem single (h : Simple r v) (f : Block m → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (Fintype.card (Block m) : ℝ) * (∑ x : Full r, f (C.get x)) ≤
    (Fintype.card (Full r) : ℝ) * ((CayleyCut.cost (6*W m^2) : ℝ) * ∑ a, f a) :=
  C.region.dominate h C.boundary_card f hf

theorem double (h : Simple r v) (T : Chart r m) (sep : ∀ i ∈ C.insideSet, i ∉ T.insideSet)
    (f g : Block m → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    (Fintype.card (Block m) : ℝ)^2 * (∑ x : Full r, f (C.get x) * g (T.get x)) ≤
    (Fintype.card (Full r) : ℝ) * ((CayleyCut.cost (12*W m^2) : ℝ) * ((∑ a, f a) * ∑ b, g b)) := by
  let U := C.region.together T.region sep
  have b : U.cut.card ≤ 12*W m^2 := by
    change (C.boundary ∪ T.boundary).card ≤ _
    exact (card_union_le _ _).trans ((Nat.add_le_add C.boundary_card T.boundary_card).trans
      (by omega))
  have l := U.dominate h b (fun p => f p.1 * g p.2)
    (fun a => mul_nonneg (hf _) (hg _))
  rw [Fintype.card_prod,Nat.cast_mul,← sq,Fintype.sum_prod_type] at l
  simpa only [U,Region.together,region,← mul_sum,← sum_mul] using l

end Chart

end
end DiamondDimerizationEntropy.CubicWindow
