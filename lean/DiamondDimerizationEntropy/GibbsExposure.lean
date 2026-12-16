module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsExposure.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsProbe
public import DiamondDimerizationEntropy.GibbsContinuity

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

/-- A uniform quadratic separation over a single compact face. -/
def Exposed (h a v : Tilt) :=
  a ∈ contacts h ∧ ∀ b ∈ contacts h, ∀ i, (b i-a i)^2 ≤ work v a - work v b

variable {v : Tilt}

theorem ray_work (h v a : Tilt) (t : ℝ) :
    work (ray h v t) a = work h a + t*work v a := by
  simp only [ray,work,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem ray_move (h v : Tilt) {t : ι → ℝ} (e : Tendsto t U (𝓝 0)) :
    Tendsto (fun i => ray h v (t i)) U (𝓝 h) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [ray,zero_mul,add_zero] using (e.mul_const (v j)).const_add (h j)

theorem plus_work (l b : Tilt) (i : Fin 4) :
    work (plus l i) b = work l b + b i := by
  simp [plus,work,add_mul,ite_mul,sum_add_distrib]

theorem minus_work (l b : Tilt) (i : Fin 4) :
    work (minus l i) b = work l b - b i := by
  simp [minus,work,sub_mul,ite_mul,sum_sub_distrib]

theorem Exposed.unique (e : Exposed h a v) (hb : b ∈ contacts h) (g : work v a ≤ work v b) :
    a = b := by
  funext i
  have y := e.2 b hb i
  nlinarith only [y,g]

theorem Exposed.test (e : Exposed h a v) {ε : ℝ} (he : 0 < ε) :
    ∃ l : Tilt, ∀ i : Fin 4, ∀ b ∈ contacts h,
      work (plus l i) b - work (plus l i) a < ε ∧
      work (minus l i) b - work (minus l i) a < ε := by
  let l : Tilt := fun j => v j / ε
  have eq (x : Tilt) : ε * work l x = work v x := by
    unfold work l
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by field_simp
  refine ⟨l,fun i b hb => ?_⟩
  rw [plus_work,plus_work,minus_work,minus_work]
  have c := e.2 b hb i
  rw [← eq,← eq] at c
  constructor <;> apply lt_of_mul_lt_mul_left _ he.le
  · nlinarith only [c,sq_nonneg (b i-a i-ε/2),sq_pos_of_pos he]
  · nlinarith only [c,sq_nonneg (b i-a i+ε/2),sq_pos_of_pos he]

theorem contact_closed [U.NeBot] {X : ι → Tilt} (hf : Tendsto f U (𝓝 h))
    (ha : Tendsto X U (𝓝 a)) (p : ∀ i, X i ∈ contacts (f i)) (mem : a ∈ domain) :
    a ∈ contacts h := by
  refine ⟨mem,fun k => ?_⟩
  exact le_of_tendsto (((continuous_bulkP.tendsto h).comp hf).add
    (work_limit (tendsto_const_nhds.sub hf) ha)) (.of_forall fun i => (p i).2 k)
end

end DiamondDimerizationEntropy.PairGraph
