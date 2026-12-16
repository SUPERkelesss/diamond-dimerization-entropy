module

public import DiamondDimerizationEntropy.SwitchTrace
public import DiamondDimerizationEntropy.MeshShrink
@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (bulkP)
open DiamondDimerizationEntropy.Blocks (axis)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {U V : Flow G} {T N t : ℕ} {K f b g : G → ℝ} {σ τ : ℕ → Bool}
  {β r ε δ M C h D η : ℝ}

def addTrace (U : Flow G) (b : G → ℝ) : Flow G :=
  ⟨fun k p => U.b k p + b p,U.j,U.q⟩

omit [Fintype G] in
theorem Free.addTrace_div (u : Free x y 1 σ t U) (b : G → ℝ) :
    (addTrace U b).Div x y 1 t := by
  intro k hk p
  simp only [addTrace,u.div k hk p]
  ring

theorem patch_cost [NeZero N] (u : Free x y 1 σ t U) (ht : t ≤ N)
    (rr : 0 < r) (rr' : r ≤ 1) (hf : ∀ p, |f p| ≤ C)
    (hb : ∀ p, |b p| ≤ r/8) :
    let W := (addTrace U b).scale (1-r)
    Free x y 1 σ t W ∧ net N U σ t f ≤ net N W σ t f + r*(2*C+bulkP 0) := by
  let V := addTrace U b
  let W := V.scale (1-r)
  have g : 0 ≤ 1-r := sub_nonneg.mpr rr'
  have t₁ (k) (_ : k < t) (p i) :
      |V.row σ k p i - U.row σ k p i| ≤ r/4 := by
    have z (x : ℝ) : |x-x| ≤ r/8 := by rw [sub_self,abs_zero]; positivity
    have y : |V.b (k+1) p - U.b (k+1) p| ≤ r/8 := by
      simpa only [V,addTrace,add_sub_cancel_left] using hb p
    exact (marks_near y (z _) (z _) i).trans_eq (by ring)
  obtain ⟨ok,le⟩ := recover_energy u.ok rr rr' t₁
  change energy W σ t ≤ energy U σ t + _ at le
  refine ⟨⟨(u.addTrace_div b).scale _,ok,?_⟩,?_⟩
  · intro p
    simp only [Flow.scale,addTrace,abs_mul,abs_of_nonneg g]
    have m := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (u.base p) (hb p))) g
    linarith only [m,rr,sq_nonneg r]
  have gain_le : gain U f - gain W f ≤ 2*r*C := by
    rw [gain,gain,← expect_sub_distrib]
    refine expect_le univ_nonempty fun p _ => ?_
    rw [← mul_sub,mul_comm]
    apply (le_abs_self _).trans
    rw [abs_mul]
    refine mul_le_mul ?_ (hf p) (abs_nonneg _) (by positivity)
    rw [show U.b 0 p - W.b 0 p = r*U.b 0 p-(1-r)*b p by
      simp only [W,V,Flow.scale,addTrace]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos rr,abs_of_nonneg g]
    linarith only [mul_le_of_le_one_right rr.le (u.base p),
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ rr.le)).trans (hb p),rr]
  have fee : energy W σ t / N ≤ energy U σ t / N + r*bulkP 0 := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ (res_pos N)]
    linarith only [le,mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr ht)
      (mul_nonneg rr.le bulk_nonneg)]
  change net N U σ t f ≤ net N W σ t f + _
  unfold net
  linarith only [gain_le,fee]

def remainder (U : Flow G) (t : ℕ) : Flow G :=
  ⟨fun k => U.b (t+k),fun k => U.j (t+k),fun k => U.q (t+k)⟩

theorem Sealed.split (u : Sealed x y 1 σ T U) (ht : t ≤ T) :
    ∃ V, Sealed x y 1 (rest σ t) T V ∧ V.b 0 = U.b t ∧
      energy U σ T = energy U σ t + energy V (rest σ t) T := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
  have r : Sealed x y 1 (rest σ t) l (remainder U t) :=
    ⟨⟨fun k hk => u.div (t+k) (by omega),fun k hk => u.ok (t+k) (by omega),
      u.toFree.bound ht⟩,u.top⟩
  have v := Sealed.join r.toFree (blank_sealed x y 1 (rest (rest σ t) l) t) r.top
  refine ⟨Mesh.join (remainder U t) l (blank G),by rwa [Nat.add_comm t l],?_,?_⟩
  · funext p; simp [Mesh.join,remainder]
  rw [show energy (Mesh.join (remainder U t) l (blank G)) (rest σ t) (t+l) =
      energy (remainder U t) (rest σ t) l by rw [Nat.add_comm t l,join_energy,blank_energy,add_zero]]
  rw [energy,sum_range_add]; rfl

end
end DiamondDimerizationEntropy.Mesh
