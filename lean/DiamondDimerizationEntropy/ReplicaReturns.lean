module

/- Adapted from ice-residual-entropy/lean/IceEntropy/ReplicaReturns.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ReplicaSupport

/-! Diminishing returns for two positive changes of the external
fields. The proof only uses the two-port correlation inequality
after tilting all the other weights. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Replica
open Finset Real
noncomputable section
variable {Ω ι : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq ι]
  {b : Ω → ι → Bool} {s : Finset ι} {i j : ι} {a c : ℝ}

def tiltBy (b : Ω → ι → Bool) (s : Finset ι) (g : ι → ℝ) (x : Ω) :=
  exp (∑ k ∈ s, g k * ((b x k).toNat : ℝ))

def massAt (b : Ω → ι → Bool) (s : Finset ι) (g : ι → ℝ) := ∑ x, tiltBy b s g x

def priceAt (b : Ω → ι → Bool) (s : Finset ι) (g : ι → ℝ) := log (massAt b s g)

omit [DecidableEq ι] in
theorem massAt_pos (b : Ω → ι → Bool) (s : Finset ι) (g : ι → ℝ) :
    0 < massAt b s g := sum_pos (fun _ _ => exp_pos _) univ_nonempty

omit [Nonempty Ω] [DecidableEq ι] in
theorem Positive.tiltAll (p : Positive b (fun _ => 1) s) (g : ι → ℝ) :
    Positive b (tiltBy b s g) s := by
  unfold tiltBy
  simpa only [one_mul] using p.exponential (fun i u => g i * (u.toNat:ℝ)) (Subset.refl s)

omit [Nonempty Ω] in
theorem massAt_pair (b : Ω → ι → Bool) (hi : i ∈ s) (hj : j ∈ s)
    (g : ι → ℝ) (a c : ℝ) :
    let z := joint b (tiltBy b s g) i j
    massAt b s (g + Pi.single i a + Pi.single j c) =
      z false false + z false true * exp c + z true false * exp a + z true true * (exp a*exp c) := by
  let v (x : ℝ) (t : Bool) := exp (x * (t.toNat:ℝ))
  have h (x : Ω) (k : ι) (hk : k ∈ s) (g : ι → ℝ) (q : ℝ) :
      tiltBy b s (g + Pi.single k q) x = tiltBy b s g x * v q (b x k) := by
    have e : (∑ l ∈ s, (Pi.single k q : ι → ℝ) l * ((b x l).toNat:ℝ)) = q * ((b x k).toNat:ℝ) := by
      rw [sum_eq_single_of_mem k hk]
      · simp
      exact fun l _ ne => by simp [Pi.single_eq_of_ne ne]
    simp only [tiltBy,Pi.add_apply,add_mul,sum_add_distrib,e,exp_add,v]
  simp only [massAt,h _ j hj,h _ i hi,mul_assoc]
  rw [split_joint b _ i j (fun u w => v a u * v c w)]
  simp [v]

theorem Positive.pair (p : Positive b (fun _ => 1) s) (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) (ha : 0 ≤ a) (hc : 0 ≤ c) (g : ι → ℝ) :
    priceAt b s (g + Pi.single i a + Pi.single j c) + priceAt b s g ≤
      priceAt b s (g + Pi.single i a) + priceAt b s (g + Pi.single j c) := by
  unfold priceAt
  rw [← log_mul (massAt_pos _ _ _).ne' (massAt_pos _ _ _).ne',
      ← log_mul (massAt_pos _ _ _).ne' (massAt_pos _ _ _).ne']
  apply log_le_log (mul_pos (massAt_pos _ _ _) (massAt_pos _ _ _))
  have x := massAt_pair b hi hj g 0 0
  have y := massAt_pair b hi hj g a 0
  have z := massAt_pair b hi hj g 0 c
  simp only [Pi.single_zero,add_zero,exp_zero,mul_one,one_mul] at x y z
  rw [massAt_pair b hi hj g a c,x,y,z]
  have d := (p.tiltAll g).correlation hi hj ne
  have e := mul_nonneg (mul_nonneg
    (sub_nonneg.mpr (one_le_exp_iff.mpr ha)) (sub_nonneg.mpr (one_le_exp_iff.mpr hc)))
    (sub_nonneg.mpr d)
  linarith only [e]

end
end DiamondDimerizationEntropy.Replica
