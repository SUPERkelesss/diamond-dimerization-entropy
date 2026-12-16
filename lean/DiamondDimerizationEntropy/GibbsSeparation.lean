module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsSeparation.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsConcentration
public import DiamondDimerizationEntropy.GibbsDiameter

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Finset Grid3 GridIce Filter Topology
noncomputable section
variable {ι : Type} {U : Filter ι} {N : ι → ℕ} {f : ι → Tilt} {h a b : Tilt}

theorem expose_approx {v : Tilt} (e : Exposed h a v) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (p : pressure n h ≤ bulkP h + t^2) :
    work v a ≤ work v (slope n (ray h v t)) + t := by
  have d := e.1.2 (ray h v t)
  have l := pressure_ge n (ray h v t)
  have u := pressure_support n (ray h v t) h
  rw [work_sub,ray_work] at d
  change pressure _ _ + work (h - ray h v t) _ ≤ _ at u
  rw [work_sub,ray_work] at u
  apply le_of_mul_le_mul_left _ ht
  linarith only [d,l,u,p]

theorem expose_limit {v : Tilt} {t : ι → ℝ} (V : Ultrafilter ι) (e : Exposed h a v)
    (grow : Tendsto N (V : Filter ι) atTop)
    (ht : Tendsto t (V : Filter ι) (𝓝 0)) (hp : ∀ i, 0 < t i)
    (p : ∀ i, pressure (N i) h ≤ bulkP h + (t i)^2) :
    Tendsto (fun i => slope (N i) (ray h v (t i))) (V : Filter ι) (𝓝 a) := by
  let x := fun i => slope (N i) (ray h v (t i))
  obtain ⟨b,_,hb⟩ := compact_domain.ultrafilter_le_nhds' (V.map x)
    (show ∀ᶠ i in (V : Filter ι), x i ∈ domain from .of_forall fun i => slope_mem _ _)
  have xb : Tendsto x (V : Filter ι) (𝓝 b) := hb
  have bc := contact_limit grow (ray_move h v ht) xb
  have lim := (work_limit (f := fun _ => v) tendsto_const_nhds xb).add ht
  rw [add_zero] at lim
  have y := e.unique bc (ge_of_tendsto lim (.of_forall fun i => expose_approx e _ (hp i) (p i)))
  rw [y]
  exact xb

theorem approx_pressure (h : Tilt) :
    ∃ (N : ℕ → ℕ) (t : ℕ → ℝ), Tendsto N atTop atTop ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ i, 0 < t i) ∧ ∀ i, pressure (N i) h ≤ bulkP h + (t i)^2 := by
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  have hp (i : ℕ) : 0 < t i := by unfold t; positivity
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have x (i : ℕ) : ∃ n ≥ i, pressure n h ≤ bulkP h + (t i)^2 :=
    ((eventually_ge_atTop i).and ((pressure_limit h).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ (sq_pos_of_pos (hp i)))))).exists
  choose N big close using x
  exact ⟨N,t,tendsto_atTop_mono big tendsto_id,ht,hp,close⟩

theorem vertical_le {v w : Tilt} (e : Exposed h a v) (g : Exposed h b w)
    (p : ∀ i, 0 < a i+b i ∧ a i+b i < 2) : a 3 ≤ b 3 := by
  obtain ⟨N,t,grow,ht,hp,close⟩ := approx_pressure h
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have le : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have gn := grow.mono_left le
  have st := ht.mono_left le
  have va := expose_limit V e gn st hp close
  have vb := expose_limit V g gn st hp close
  have cv := ray_move h v st
  have cw := ray_move h w st
  have sum : ∑ i, midpoint a b i = 1 := by
    simp only [midpoint,div_eq_mul_inv,← sum_mul,sum_add_distrib,e.1.1.2,g.1.1.2]
    norm_num
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => min (a i+b i) (2-(a i+b i))) univ_nonempty
  have pos : 0 < min (a i+b i) (2-(a i+b i)) :=
    lt_min (p i).1 (sub_pos.mpr (p i).2)
  apply drift_le gn (near_of_tendsto cv) (near_of_tendsto cw)
    (e.concentrates gn cv va) (g.concentrates gn cw vb)
    (tendsto_pi_nhds.mp va 3) (tendsto_pi_nhds.mp vb 3) sum pos
  intro j
  have q := le_min_iff.mp (hi j (mem_univ _))
  unfold midpoint
  constructor <;> linarith only [q.1,q.2]

/-- Two quadratically exposed currents in the same pressure face
cannot disagree in vertical flux if their midpoint has strict slack. -/
theorem vertical_eq {v w : Tilt} (e : Exposed h a v) (g : Exposed h b w)
    (p : ∀ i, 0 < a i+b i ∧ a i+b i < 2) : a 3 = b 3 :=
  le_antisymm (vertical_le e g p) (vertical_le g e (fun i => by rw [add_comm]; exact p i))
end

end DiamondDimerizationEntropy.PairGraph
