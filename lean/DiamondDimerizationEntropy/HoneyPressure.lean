module

/- Adapted from ice-residual-entropy/lean/IceEntropy/HoneyPressure.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.HoneyRead
public import DiamondDimerizationEntropy.HoneyAssemble
public import DiamondDimerizationEntropy.HoneyStrip
public import DiamondDimerizationEntropy.HoneyLimit
public import DiamondDimerizationEntropy.HoneyArcValue
public import DiamondDimerizationEntropy.HoneyFrozenLimit
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace DiamondDimerizationEntropy.Honey
open Grid3 GridIce PairGraph Finset
noncomputable section
variable {m : ℕ}
open Filter Topology Real

def readSolid (X : SolidSet m) : StackSet m :=
  fun z => ⟨unpack (view X.val.val) z,unpack_valid _ X.property z⟩

theorem read_view (X : SolidSet m) :
    view X.val.val = lay (fun z => (readSolid X z).val) := (lay_unpack _ X.property).symm

theorem read_bij (m : ℕ) : Function.Bijective (readSolid (m:=m)) := by
  constructor
  · intro X Y h
    apply Subtype.ext
    apply view_inj
    rw [read_view X,read_view Y,h]
  intro W
  obtain ⟨X,h⟩ := exists_solid W
  refine ⟨X,?_⟩
  funext z
  apply Subtype.ext
  change unpack (view X.val.val) z = (W z).val
  rw [h,unpack_lay]

theorem full_factor (h : Tilt) (m : ℕ) :
    solidSum (cube 0 m) h = Real.exp (vol m*(h 2)) *
      fullSum (2*m+1) (Real.exp (h 0-h 2)) (Real.exp (h 1-h 2)) ^ (2*m+1) :=
  solid_product h (Equiv.ofBijective _ (read_bij m)) read_view

theorem face_integral (h : Tilt) :
    faceScore h = value (exp (h 0)) (exp (h 1)) (h 2) := by
  let a := exp (h 0-h 2)
  let b := exp (h 1-h 2)
  have ha : 0 ≤ a := (exp_pos _).le
  have hb : 0 < b := exp_pos _
  have f := full_limit a b (fun _ _ => full_lower ha hb.le)
    (fun _ _ => full_upper ha hb) hb
  rw [value_eq]
  apply tendsto_nhds_unique (solid_limit h)
  apply (f.const_add (h 2)).congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have p : 0 < fullSum (2*m+1) a b := lt_of_lt_of_le
    (pow_pos (one_pos.trans_le (spectrum_one _ _ _)) _) (full_lower ha hb.le (by omega))
  rw [full_factor,log_mul (exp_pos _).ne' (pow_pos p _).ne',log_exp,log_pow]
  simp only [vol,card_cube,Nat.cast_pow]
  change _ = ((_ : ℝ) + ((2*m+1:ℕ):ℝ)*Real.log (fullSum (2*m+1) a b)) / _
  have hn : 0 < ((2*m+1:ℕ):ℝ) := by positivity
  field_simp

end

end DiamondDimerizationEntropy.Honey
