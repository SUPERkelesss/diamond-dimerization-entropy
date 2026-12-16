module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshSubtract.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshBridge

/-! Subtract the conserved mean before sealing. A small dilation
towards the central state pays for the displacement even at a
saturated row. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {U : Flow G} {x y : G} {c u M r : ℝ}
  {σ : ℕ → Bool} {T : ℕ} {g : G → ℝ}

def shiftB (a : ℝ) (U : Flow G) : Flow G where
  b k p := U.b k p - a
  j := U.j
  q := U.q

omit [Fintype G] in
theorem Flow.Div.shiftB (h : U.Div x y c T) (a : ℝ) : (Mesh.shiftB a U).Div x y c T := by
  intro k hk p
  simp only [Mesh.shiftB,h k hk p]
  ring

theorem Free.subtract (a : Free x y c σ T U) (hg : ∀ p, |g p| ≤ M)
    (hr : 0 < r) (hr' : r ≤ 1) (h : |𝔼 p, U.b 0 p| ≤ r/8)
    (h' : |𝔼 p, U.b 0 p| ≤ u/2) (ht : ∀ p, |U.b T p| ≤ u/2) :
    ∃ V : Flow G, Free x y c σ T V ∧ (∀ p, |V.b T p| ≤ u) ∧ (𝔼 p, V.b T p) = 0 ∧
      U.value σ T g ≤ V.value σ T g + r*(2*M+T*bulkP 0) := by
  let z := 𝔼 p, U.b 0 p
  let W := shiftB z U
  let V := W.scale (1-r)
  have ha : 0 ≤ 1-r := sub_nonneg.mpr hr'
  have hh : (1-r)*|z| ≤ r/8 :=
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr.le)).trans h
  have near (k) (_hk : k < T) (p i) :
      |W.row σ k p i - U.row σ k p i| ≤ r/4 := by
    have e : |U.b (k+1) p-z-U.b (k+1) p| ≤ r/8 := by simpa [sub_right_comm] using h
    have e' (v : ℝ) : |v-v| ≤ r/8 := by rw [sub_self,abs_zero]; positivity
    exact (marks_near e (e' _) (e' _) i).trans_eq (by ring)
  obtain ⟨ok,cost⟩ := recover_energy a.ok hr hr' near
  have base (p) : |V.b 0 p| ≤ 1 := by
    simp only [V,W,Flow.scale,shiftB,abs_mul,abs_of_nonneg ha]
    have l := mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (a.base p) (le_refl |z|))) ha
    linarith only [l,hh,hr]
  have bot : |gain U g - gain V g| ≤ M*(2*r) := by
    refine abs_mean univ_nonempty fun p _ => ?_
    rw [← mul_sub,abs_mul]
    refine mul_le_mul (hg p) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hg p))
    rw [show U.b 0 p - V.b 0 p = r*U.b 0 p+(1-r)*z by simp only [V,W,Flow.scale,shiftB]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left (a.base p) hr.le,hh,hr]
  refine ⟨V,⟨(a.div.shiftB _).scale _,ok,base⟩,?_,?_,?_⟩
  · intro p
    simp only [V,W,Flow.scale,shiftB,abs_mul,abs_of_nonneg ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr.le)).trans
      ((abs_sub _ _).trans ((add_le_add (ht p) h').trans_eq (by ring)))
  · simp only [V,W,Flow.scale,shiftB,← mul_expect,expect_sub_distrib,Fintype.expect_const,
      a.div.mass le_rfl,z,sub_self,mul_zero]
  change energy V σ T ≤ energy U σ T + _ at cost
  rw [value_eq,value_eq]
  linarith only [(abs_le.mp bot).2,cost]

end
end DiamondDimerizationEntropy.Mesh
