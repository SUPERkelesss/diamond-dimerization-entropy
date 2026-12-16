module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ThermodynamicLimit.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.TileWiring
public import DiamondDimerizationEntropy.BoxBoundary
public import DiamondDimerizationEntropy.BoxLimit
public import DiamondDimerizationEntropy.BoxRates
public import DiamondDimerizationEntropy.PeriodicOrbits

/-!
Joint existence of the three-dimensional entropy. No constraint on the
aspect ratio is used. The argument also covers any fixed stacking period.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.ThermodynamicLimit
open PhysicalBoxes BoxRates ClosedIce NetworkCopies Filter Topology
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] (P : Pattern D)

theorem raw (u v w a b h : ℕ) [NeZero u] [NeZero v] [NeZero w]
    [NeZero a] [NeZero b] [NeZero h] :
    |Real.log (network (graph P (u*a) (v*b) (w*h))).count -
      (w:ℝ)*u*v*Real.log (network (graph P a b h)).count| ≤
      4 * ((w:ℝ)*u*v) * Fintype.card D * ((a:ℝ)*b + 2*h*b + 2*h*a) * Real.log 2 := by
  obtain ⟨S,hg,hS⟩ := BoxBoundary.exists_boundary D u v w a b h
  have H := Rewire.log_bound (graph P (u*a) (v*b) (w*h))
    (rename (divide D u v w a b h) (copies (Copies u v w) (graph P a b h))) S
    (fun p hp => TileWiring.interior_agreement P u v w a b h p.1 p.2 (hg p hp))
    (homogeneous P) (((homogeneous P).copies (Copies u v w)).rename (divide D u v w a b h))
    (preserve P u v w a b h)
  rw [count_rename, count_copies,Nat.cast_pow,Real.log_pow] at H
  simp only [Copies,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,← mul_assoc] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  exact_mod_cast hS

private theorem surface {u v w a b h d : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hd : 0 < d) {X Y : ℝ}
    (he : |X - w*u*v*Y| ≤ 4 * (w*u*v) * d * (a*b + 2*h*b + 2*h*a) * Real.log 2) :
    |X / (2*d*(u*a)*(v*b)*(w*h)) - Y / (2*d*a*b*h)| ≤
      4*Real.log 2 * (1/a + 1/b + 1/h) := by
  have heq : X / (2*d*(u*a)*(v*b)*(w*h)) - Y / (2*d*a*b*h) =
      (X - w*u*v*Y) / (2*d*(u*a)*(v*b)*(w*h)) := by field_simp
  rw [heq,abs_div,abs_of_pos (by positivity : 0 < 2*d*(u*a)*(v*b)*(w*h))]
  apply (div_le_iff₀ (by positivity)).mpr
  refine he.trans ?_
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  field_simp
  linarith only [mul_pos ha hb]

variable [Nonempty D]

theorem multiples : BoxLimit.MultipleBound (rate P) (4*Real.log 2) := by
  intro u v w a b h hu hv hw ha hb hh
  let : NeZero u := ⟨hu.ne'⟩
  let : NeZero v := ⟨hv.ne'⟩
  let : NeZero w := ⟨hw.ne'⟩
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  let : NeZero h := ⟨hh.ne'⟩
  rw [rate_eq,rate_eq, BoxLimit.error]
  push_cast
  exact surface (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (raw P u v w a b h)

def IsEntropy (s : ℝ) : Prop :=
  (∀ a b h : ℕ, 0 < a → 0 < b → 0 < h →
    |rate P a b h - s| ≤ BoxLimit.error (4*Real.log 2) a b h) ∧
  ∀ A B H : ℕ → ℕ, Tendsto A atTop atTop → Tendsto B atTop atTop →
    Tendsto H atTop atTop → Tendsto (fun n => rate P (A n) (B n) (H n)) atTop (𝓝 s)

theorem exists_entropy : ∃ s : ℝ, IsEntropy P s :=
  BoxLimit.exists_limit (by positivity) (multiples P)

def entropy : ℝ := Classical.choose (exists_entropy P)

theorem valid : IsEntropy P (entropy P) := Classical.choose_spec (exists_entropy P)

theorem unique {s : ℝ} (hs : IsEntropy P s) : s = entropy P :=
  tendsto_nhds_unique (hs.2 id id id tendsto_id tendsto_id tendsto_id)
    ((valid P).2 id id id tendsto_id tendsto_id tendsto_id)

abbrev sIc := entropy ic
abbrev sIh := entropy ih

end
end DiamondDimerizationEntropy.ThermodynamicLimit
