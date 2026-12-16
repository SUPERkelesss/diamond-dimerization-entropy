module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridEdges.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridCoarsen
public import DiamondDimerizationEntropy.ScalarGridTangent

/-! Telescoping removes every interior edge of a rectangular cell. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass MeasureTheory SlabIntegral
open scoped BigOperators
noncomputable section

variable {K l t i k : ℕ} [NeZero K] [NeZero l] {a b s ε : ℝ} {U V : P → ℝ} {p : P}

theorem scale_coord (K l : ℕ) [NeZero l] (i : ℕ) :
    coord (K*l) (i*l) = coord K i := by
  rw [coord,coord,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (res_pos l).ne']

theorem edge_x (K l : ℕ) [NeZero l] (V : P → ℝ) (i z : ℕ) :
    (𝔼 u ∈ range l, dx (K*l) V (i*l+u) z) =
      K*(V (coord K (i+1),coord (K*l) z)-V (coord K i,coord (K*l) z)) := by
  have e := sum_range_sub (fun u => node (K*l) V (i*l+u) z) l
  simp only [← Nat.add_assoc,Nat.add_zero,← Nat.succ_mul] at e
  simp only [dx,expect_eq_sum_div_card,card_range,← mul_sum]
  rw [e,node,node,scale_coord,scale_coord,Nat.cast_mul]
  have := res_pos l
  field_simp

theorem edge_z (K l : ℕ) [NeZero l] (V : P → ℝ) (x k : ℕ) :
    (𝔼 v ∈ range l, dz (K*l) V x (k*l+v)) =
      K*(V (coord (K*l) x,coord K k)-V (coord (K*l) x,coord K (k+1))) := by
  have e := sum_range_sub' (fun v => node (K*l) V x (k*l+v)) l
  simp only [← Nat.add_assoc,Nat.add_zero,← Nat.succ_mul] at e
  simp only [dz,expect_eq_sum_div_card,card_range,← mul_sum]
  rw [e,node,node,scale_coord,scale_coord,Nat.cast_mul]
  have := res_pos l
  field_simp

theorem small_coord (K l : ℕ) [NeZero l] {i u : ℕ} (h : u < l) :
    coord (K*l) (i*l+u+1) ∈ Set.Icc (coord K i) (coord K (i+1)) := by
  rw [← scale_coord K l i,← scale_coord K l (i+1),Nat.succ_mul]
  exact ⟨coord_mono _ (by omega),coord_mono _ (by omega)⟩

theorem coord_near {x y : ℝ} (hx : 0 ≤ x)
    (hy : y ∈ Set.Icc (coord K (ix K x)) (coord K (ix K x+1))) :
    dist y x ≤ 1/(K:ℝ) := by
  have w := ix_cell K hx
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [w.1,w.2,hy.1,hy.2,coord_step (ix K x) K]

theorem point_near {x z : ℝ} (hp : p ∈ box (coord K t))
    (hx : x ∈ Set.Icc (coord K (ix K p.1)) (coord K (ix K p.1+1)))
    (hz : z ∈ Set.Icc (coord K (ix K p.2)) (coord K (ix K p.2+1))) :
    (x,z) ∈ closed (coord K t) ∧ dist (x,z) p ≤ 1/(K:ℝ) := by
  obtain ⟨h,k⟩ := ix_mem hp
  exact ⟨⟨⟨(coord_le _ _).trans hx.1,(hx.2.trans (coord_mono K h)).trans_eq (coord_one K)⟩,
    ⟨(coord_le _ _).trans hz.1,hz.2.trans (coord_mono K k)⟩⟩,
    max_le (coord_near hp.1.1 hx) (coord_near hp.2.1 hz)⟩

end
end DiamondDimerizationEntropy.ScalarGrid
