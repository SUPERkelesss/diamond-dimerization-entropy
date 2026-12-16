module

public import DiamondDimerizationEntropy.DimerOptimizer

/-! The supporting background at fixed mean, with an arbitrary
transverse tilt. The complete vertical interval is asymmetric.
The compactness argument follows DiamondBackground in the ice project. -/

@[expose] public section
namespace DiamondDimerizationEntropy.DiamondBackground
open Set Filter Topology DimerCost PairGraph Prism Cylinder AngularCorner
noncomputable section
variable {b g : ℝ} {a : Tilt}

def J := Icc (-(1/4:ℝ)) (3/4)
def point (b : ℝ) : Pt := (1/4+b,0)
def select (b g : ℝ) := 1/4 - pick (point b) g
def rho (b g : ℝ) := select b g - b/3
def m (b g : ℝ) := E (point b) g (pick (point b) g)
def reference (b g : ℝ) := DimerCost.row (point b) (pick (point b) g)

theorem in_range (h : |b| ≤ 1/4) : b ∈ J := by
  obtain ⟨l,r⟩ := abs_le.mp h
  constructor <;> linarith

theorem point_mem (hb : b ∈ J) : point b ∈ triangle := by
  simp [point,triangle]
  constructor <;> linarith [hb.1,hb.2]

theorem reference_mem (hb : b ∈ J) (g : ℝ) : reference b g ∈ domain :=
  row_mem.mpr ⟨point_mem hb,(picked (point_mem hb) g).1⟩

theorem ref_formula (b g : ℝ) : reference b g =
    ![1/4-select b g,1/4+(select b g-b)/2,1/4+(select b g-b)/2,1/4+b] := by
  funext i
  fin_cases i <;> simp [reference,point,DimerCost.row,select] <;> ring

theorem value (b g : ℝ) : m b g = charge (reference b g) - g*rho b g := by
  simp only [m,E,reference,response,rho,select,point]
  ring

theorem select_continuous :
    ContinuousOn (fun p : ℝ × ℝ => select p.1 p.2) (J ×ˢ univ) := by
  have c : Continuous (fun p : ℝ × ℝ => (point p.1,p.2)) := by unfold point; fun_prop
  exact continuousOn_const.sub (pick_continuous.comp c.continuousOn
    (fun _ h => ⟨point_mem h.1,mem_univ _⟩))

theorem rho_continuous : ContinuousOn (fun p : ℝ × ℝ => rho p.1 p.2) (J ×ˢ univ) :=
  select_continuous.sub (continuous_fst.div_const 3).continuousOn

theorem m_continuous : ContinuousOn (fun p : ℝ × ℝ => m p.1 p.2) (J ×ˢ univ) := by
  have c : Continuous (fun p : ℝ × ℝ => (point p.1,p.2)) := by unfold point; fun_prop
  have e : MapsTo (fun p : ℝ × ℝ => (point p.1,p.2)) (J ×ˢ univ) (triangle ×ˢ univ) :=
    fun _ h => ⟨point_mem h.1,mem_univ _⟩
  simpa only [Function.comp_def,m] using value_continuous.comp c.continuousOn e

theorem average (ha : a ∈ domain) (e : a 3 = 1/4 + b) :
    DimerCost.row (point b) (a 0) ∈ domain ∧ charge (DimerCost.row (point b) (a 0)) ≤ charge a := by
  let p := Equiv.swap (1:Fin 4) 2
  have r := permute_mem p ha
  have t := ha.2
  rw [Fin.sum_univ_four] at t
  have eq : DimerCost.row (point b) (a 0) = PairGraph.midpoint a (a ∘ p) := by
    funext i
    fin_cases i <;> norm_num [point,DimerCost.row,PairGraph.midpoint,p,Equiv.swap_apply_def] <;> linarith
  rw [eq]
  refine ⟨midpoint_mem ha r,?_⟩
  have v := entropy_mix ha r (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  have w : PairGraph.mix (1/2) (1/2) a (a ∘ p) = PairGraph.midpoint a (a ∘ p) := by
    funext i; unfold PairGraph.mix PairGraph.midpoint; ring
  rw [w,show entropy (a ∘ p) = entropy a from swap_entropy 1 2 ha] at v
  unfold charge
  linarith only [v]

theorem lower (ha : a ∈ domain) (e : a 3 = 1/4 + b) (g : ℝ) :
    m b g ≤ charge a - g*((a 1+a 2-2*a 0)/3) := by
  obtain ⟨p,h⟩ := average ha e
  obtain ⟨u,v⟩ := row_mem.mp p
  have w := (picked u g).2 _ v
  have t := ha.2
  rw [Fin.sum_univ_four] at t
  have l : response (point b) (a 0) = (a 1+a 2-2*a 0)/3 := by
    simp only [response,point]; linarith
  change m b g ≤ E (point b) g (a 0) at w
  rw [E,l] at w
  exact w.trans (sub_le_sub h le_rfl)

theorem select_zero (hb : b ∈ J) : select b 0 = b/3 := by
  let a := reference b 0
  have h := reference_mem hb 0
  let p := Equiv.swap (0:Fin 4) 1
  have e : (a ∘ p) 3 = 1/4+b := by simp [p,Equiv.swap_apply_def,a,ref_formula]
  obtain ⟨v,l⟩ := average (permute_mem p h) e
  have w : charge (a ∘ p) = charge a := by
    unfold charge; rw [show entropy (a ∘ p) = entropy a from swap_entropy _ _ h]
  rw [w] at l
  have y : (a ∘ p) 0 = pick (point b) 0 := by
    apply DimerCost.unique (point_mem hb) (row_mem.mp v).2
    simpa only [E,zero_mul,sub_zero,a,reference] using l
  change (a ∘ p) 0 = _ at y
  rw [Function.comp_apply,show p 0 = 1 from Equiv.swap_apply_left _ _] at y
  have d : a 1 = 1/4 + (select b 0 - b)/2 := by rw [show a = _ from ref_formula b 0]; rfl
  unfold select at d ⊢
  linarith only [y,d]

theorem rho_zero (hb : b ∈ J) : rho b 0 = 0 := by rw [rho,select_zero hb,sub_self]

/-- Uniform in the mean, even without convergence of the slow coordinates. -/
theorem rho_small {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ b ∈ J, ∀ g : ℝ, |g| < δ → |rho b g| < ε := by
  have u := (show IsCompact (J ×ˢ Icc (-(1/2:ℝ)) (1/2)) from isCompact_Icc.prod isCompact_Icc)
    |>.uniformContinuousOn_of_continuous (rho_continuous.mono
      (Set.prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuousOn_iff.mp u ε he
  refine ⟨min d (1/2),by positivity,?_⟩
  intro b hb g hg
  have l := lt_min_iff.mp hg
  have e := h (x := (b,g)) ⟨hb,abs_le.mp l.2.le⟩ (y := (b,0))
    ⟨hb,show (0:ℝ) ∈ Icc (-(1/2:ℝ)) (1/2) by norm_num⟩
    (by simp [Prod.dist_eq,l.1])
  simpa [Real.dist_eq,rho_zero hb] using e

theorem rho_limit {B G : ℕ → ℝ} (hb : ∀ n, B n ∈ J) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun n => rho (B n) (G n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := rho_small he
  filter_upwards [Metric.tendsto_nhds.mp hg δ hd] with n hn
  simpa [Real.dist_eq] using h _ (hb n) _ (by simpa [Real.dist_eq] using hn : |G n| < δ)

end
end DiamondDimerizationEntropy.DiamondBackground
