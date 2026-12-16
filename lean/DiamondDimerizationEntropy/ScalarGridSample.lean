module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ScalarGridSample.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ScalarGridNodes

/-! Sampling preserves the scalar constraint, the prescribed mean and all cumulative bottom fluxes exactly. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ScalarGrid
open Finset Mesh Filter Topology LogGeometry PlaneClass
open scoped BigOperators
noncomputable section

variable {N t i k : ℕ} [NeZero N] {a b B : ℝ} {U : P → ℝ}
  {J : Flow (ZMod N)}

theorem dz_wrap (p : Period 1 B U) (x : ZMod N) (k : ℕ) :
    dz N U ((x-1).val+1) k = dz N U x.val k := by
  have e : x.val = (((x-1).val+1:ℕ):ZMod N).val := by simp
  have l : (x-1).val+1 ≤ N := (x-1).val_lt
  rcases l.eq_or_lt with d|d
  · rw [e,d,ZMod.natCast_self,ZMod.val_zero,dz,dz]
    have h (j) : node N U N j = node N U 0 j+B := by simpa using node_period (N := N) p 0 j
    rw [h,h,add_sub_add_right_eq_sub]
  rw [e,ZMod.val_natCast_of_lt d]

theorem sample_div (p : Period 1 B U) (N t : ℕ) [NeZero N] :
    (sample N U).Div 1 0 1 t := by
  intro k _ x
  simp only [sample,diff,sub_zero,sub_self,add_zero,one_mul,dz_wrap p]
  unfold dx dz
  ring

theorem partial_dx (N : ℕ) [NeZero N] (U : P → ℝ) (i k : ℕ) :
    (∑ x ∈ range i, dx N U x k)/N = node N U i k-node N U 0 k := by
  simp only [dx,← mul_sum,mul_div_cancel_left₀ _ (res_pos N).ne']
  exact sum_range_sub (fun x => node N U x k) i

theorem sample_mass (p : Period 1 B U) (N : ℕ) [NeZero N] (k : ℕ) :
    (𝔼 x, (sample N U).b k x) = B := by
  change (𝔼 x : ZMod N, dx N U x.val k) = _
  rw [Slow.zavg_val N (fun j => dx N U j k),expect_eq_sum_div_card,card_range,partial_dx]
  have h := node_period (N := N) p 0 k
  rw [zero_add] at h
  rw [h,add_sub_cancel_left]

theorem sample_valid (p : Period 1 B U) (l : Lip a b U) (N t : ℕ) [NeZero N] :
    Valid a b B t (sample N U) :=
  ⟨sample_mass p _ _,fun _ _ _ => dx_bound l _ _,fun _ _ _ => dz_bound l _ _,sample_div p _ _⟩

omit [NeZero N] in
theorem sample_presents (N t : ℕ) (U : P → ℝ) : Presents N t U (sample N U) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Presents.bottom (p : Presents N t U J) (h : i ≤ N) :
    (∑ x ∈ range i, J.b 0 x)/N = U (coord N i,0)-U (0,0) := by
  rw [p.1 _ (Nat.zero_le _)]
  have e := sum_congr (s₁ := range i) rfl (f := fun x => (sample N U).b 0 x)
    (g := fun x => dx N U x 0) fun x hx => by
      simp only [sample,ZMod.val_natCast_of_lt ((mem_range.mp hx).trans_le h)]
  rw [e,partial_dx,node,node,coord_zero]

end
end DiamondDimerizationEntropy.ScalarGrid
