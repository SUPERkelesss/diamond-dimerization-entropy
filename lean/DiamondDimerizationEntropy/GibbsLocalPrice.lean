module

/- Adapted from ice-residual-entropy/lean/IceEntropy/GibbsLocalPrice.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.GibbsLocalEdge
public import DiamondDimerizationEntropy.GibbsConcentration
public import DiamondDimerizationEntropy.GibbsEntropy
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A finite-block bound uniform in the prices of all incident bonds.
Average the translated prices before taking the large-box limit. No
ergodic theorem or prescribed microscopic boundary state is needed. -/

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset Filter Topology
noncomputable section

abbrev LocalField (σ : Stack) (D : Finset Cell) := Bond σ D → ℝ
abbrev Price (σ : Stack) (D : Finset Cell) := LocalField σ D →ₗ[ℝ] ℝ

def marks {σ : Stack} {D : Finset Cell} (X : Bits) : LocalField σ D :=
  restrictFlow σ D (flow X)

def flat {σ : Stack} {D : Finset Cell} (a : Tilt) : LocalField σ D :=
  fun e => a e.val.2

def logBlock {σ : Stack} {D : Finset Cell} (L : Price σ D) :=
  Real.log (∑ X : Table σ D, Real.exp (L (marks X.val)))

variable {d : ℕ}

def uniformPrice (d : ℕ) (h : Tilt) : Price diamond (cube 0 d) where
  toFun F := ∑ x : ↥(cube 0 d), ∑ i, h i * F (fromCell diamond (cube 0 d) x i)
  map_add' := by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro a f
    simp only [RingHom.id_apply, Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm a]

theorem uniform_eval (X : Bits) (h : Tilt) :
    uniformPrice d h (marks X) = energy (cube 0 d) h X := by
  exact sum_attach (cube 0 d) (fun x => ∑ i, h i * flow X (x,i))

theorem uniform_flat (h a : Tilt) :
    uniformPrice d h (flat a) = vol d * work h a := by
  change ∑ _x : ↥(cube 0 d), work h a = _
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,vol]

def offsetPrice (L : Price diamond (cube 0 d)) (i : Fin 4) :=
  L (flat (fun j => if i = j then 1 else 0)) / vol d

theorem offset_flat (L : Price diamond (cube 0 d)) (a : Tilt) :
    vol d * work (offsetPrice L) a = L (flat a) := by
  have e : (flat a : LocalField diamond (cube 0 d)) =
      ∑ i : Fin 4, a i • (flat (fun j => if i = j then 1 else 0) :
        LocalField diamond (cube 0 d)) := by
    funext p
    simp [flat]
  rw [e,map_sum,work,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,offsetPrice,← mul_assoc,mul_div_cancel₀ _ (vol_pos d).ne',mul_comm]

private theorem demand_eq (N : ℕ) (h : Tilt) (L : Price diamond (cube 0 d)) :
    demand N d h (fun X => L (marks X)) =
      L (fun e => observed N d h e.val) / vol d := by
  let f (o : Cell) (X : Table diamond (cube 0 N)) : LocalField diamond (cube 0 d) :=
    marks (piece d o X.val)
  have eq : (fun e : Bond diamond (cube 0 d) => observed N d h e.val) =
      (vol N)⁻¹ • ∑ o ∈ cube 0 (N-d), ∑ X, density diamond (cube 0 N) h X • f o X := by
    funext e
    simp [observed,expectation,div_eq_inv_mul,f,marks,restrictFlow]
  rw [eq,map_smul]
  simp only [map_sum,map_smul,smul_eq_mul,demand,expectation,f]
  rw [← div_eq_inv_mul,div_div,mul_comm (vol N)]

private theorem offset_lower (L : Price diamond (cube 0 d)) :
    bulkP (offsetPrice L) ≤ logBlock L / vol d := by
  let h := offsetPrice L
  let V := L - uniformPrice d h
  let v := fun X : Bits => V (marks X)
  obtain ⟨a,_,N,hN,ha⟩ := compact_domain.tendsto_subseq (fun n => slope_mem n h)
  have cv : Continuous V := V.continuous_of_finiteDimensional
  have obs : Tendsto (fun n => fun e : Bond diamond (cube 0 d) => observed (N n) d h e.val)
      atTop (𝓝 (flat a)) :=
    tendsto_pi_nhds.mpr fun e => observed_limit hN.tendsto_atTop ha e.property
  have lim : Tendsto (fun n => demand (N n) d h v) atTop (𝓝 0) := by
    have q := ((cv.tendsto _).comp obs).div_const (vol d)
    have eq : V (flat a) = 0 := by
      rw [show V = L - uniformPrice d h from rfl,LinearMap.sub_apply,uniform_flat]
      exact sub_eq_zero.mpr (offset_flat L a).symm
    rw [eq,zero_div] at q
    simpa only [Function.comp_def,v,demand_eq] using q
  have eq : blockCost d h v = logBlock L / vol d := by
    simp only [blockCost,localLog,v,V,LinearMap.sub_apply,uniform_eval,add_sub_cancel,logBlock]
  rw [← eq]
  by_contra! hn
  let r := (blockCost d h v - bulkP h)/2
  have neg : r < 0 := by change blockCost d h v < bulkP h at hn; unfold r; linarith
  have bound := demand_limit hN.tendsto_atTop (f := fun _ => h) tendsto_const_nhds d v
    (show blockCost d h v - bulkP h < r from by unfold r; linarith)
  exact neg.not_ge (le_of_tendsto lim bound)

/-- This holds also at boundary currents and with arbitrary real
prices on the stubs. The normalization is by the number of cells. -/
theorem flat_lower {a : Tilt} (ha : a ∈ domain) (L : Price diamond (cube 0 d)) :
    vol d * entropy a + L (flat a) ≤ logBlock L := by
  rw [← offset_flat,← mul_add,mul_comm]
  exact (le_div_iff₀ (vol_pos d)).mp
    ((le_sub_iff_add_le.mp (entropy_le ha (offsetPrice L))).trans (offset_lower L))

end
end DiamondDimerizationEntropy.PairGraph
