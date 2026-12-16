module

public import DiamondDimerizationEntropy.RawPartition
@[expose] public section
namespace DiamondDimerizationEntropy.Prism
noncomputable def bill (H W : ℕ) (B : ℕ → Raw → PairGraph.Tilt) := total H W (fun k p => charge (B k p))
end DiamondDimerizationEntropy.Prism

namespace DiamondDimerizationEntropy.Blocks
open Grid3 GridIce PairGraph OpenRouting SurfaceBlocks Finset Real
noncomputable section
variable {I : Type} {d m : ℕ}

open CubicWindow (Foot W)
open Prism
variable {R : ℕ}

open OpenRouting.Packing (wire)
theorem horizontal_cell (m k : ℕ) (p : Raw) (j : Fin 3) :
    GridIce.dst diamond j.castSucc (cell m k p) = cell m k (p + hop (plus k) j) := by
  fin_cases j <;> ext <;>
    simp [cell,hop,GridIce.dst,diamond,off,plus,Prism.sign,e1,e2] <;> ring

theorem vertical_cell (m k : ℕ) (p : Raw) :
    GridIce.dst diamond 3 (cell m k p) = cell m (k+1) p := by
  ext <;> simp [cell,GridIce.dst,off,e3]; ring

variable (h : width m = R * width d) (F : Fields d (Index R R))

def view : Rows := fun k p b j =>
  (split h).pack.current F ((node m k p,b),j) + 1/4

theorem view_at (i : Index R R) (x : Tile d) (b : Bool) (j : Fin 4) :
    view h F (level i x) (pos plus i x) b j = F i (wire x b j) := by
  rw [view,location h]
  let B := (split h).pack
  change B.coord ((B.loc (i,x),b),B.port j) (F-half d _) + 1/4 = _
  rw [Packing.coord_in]
  exact sub_add_cancel _ _

theorem valid (hf : SurfaceBlocks.Feasible F) (hj : (split h).pack.Joined F) :
    Valid plus (R*width d) (R*width d) (view h F) := by
  have link (x y : Tile m) (i : Fin 4) (e : GridIce.dst diamond i x.val = y.val) :
      (split h).pack.current F ((x,false),i) = (split h).pack.current F ((y,true),i) := by
    obtain ⟨s,t⟩ := meets _ _ _ e
    have a := hj _ s (Packing.Covered.all _) (Packing.Covered.all _)
    rw [t] at a
    exact a
  constructor
  · intro k hk p hp b
    have s : (k,p) ∈ Prism.box (R*width d) (R*width d) := mem_product.mpr ⟨mem_range.mpr hk,hp⟩
    rw [← image_place plus] at s
    obtain ⟨⟨i,x⟩,_,q⟩ := mem_image.mp s
    simp only [place,Prod.mk.injEq] at q
    rw [← q.1,← q.2,show view h F (level i x) (pos plus i x) b =
      fun j => F i (wire x b j) from funext (view_at h F i x b)]
    exact (feasible_rows _).mp (hf i) x b
  · intro k hk p hp j hq
    rw [← h] at hk hp hq
    apply congrArg (· + 1/4) (link _ _ _ _)
    rw [node_ok hk hp,node_ok hk hq,horizontal_cell]
  intro k hk p hp
  rw [← h] at hk hp
  apply congrArg (· + 1/4) (link _ _ _ _)
  rw [node_ok (Nat.lt_of_succ_lt hk) hp,node_ok hk hp,vertical_cell]

theorem view_reward (g : Raw → ℝ) :
    (∑ k ∈ basePorts m, lift (prices m g) k * (split h).pack.current F k) =
      Prism.reward (R*width d) g (view h F) := by
  rw [lift_sum,Prism.reward,← h,square_sum]
  simp only [bottom,view,at_bottom,add_sub_cancel_right,prices]

include h in
theorem upper {ε : ℝ} (hd : 0 < d) (good : GoodSize d ε) (g : Raw → ℝ) :
    ∃ A B, Valid plus (R*width d) (R*width d) A ∧ Averaged plus R R d A B ∧
      freeLog (prices m g) ≤ Prism.reward (R*width d) g A -
        bill (R*width d) (R*width d) B + volume (R*width d) (R*width d) * (rimFrac d+ε) := by
  obtain ⟨F,hf,hj,b⟩ := (split h).pack.upper hd good
    (fun k _ => Packing.Covered.all _) (base_exposed m) (lift (prices m g))
  obtain ⟨B,hb⟩ := spread plus (fun i => blockMean (F i)) d
  refine ⟨view h F,B,valid h F hf hj,?_,?_⟩
  · intro i x
    rw [hb]
    funext j
    simp_rw [view_at]
    rfl
  have fee : bill (R*width d) (R*width d) B =
      ∑ i, vol d * (bulkP 0 - entropy (blockMean (F i))) := by
    rw [bill,total_tiles plus]
    simp only [hb,Prism.charge,sum_const,card_univ,Fintype.card_coe,vol,nsmul_eq_mul]
  rw [view_reward,volume_eq,lift_action] at b
  rw [fee]
  exact b

end
end DiamondDimerizationEntropy.Blocks
