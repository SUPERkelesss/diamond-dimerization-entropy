module

/- Adapted from ice-residual-entropy/lean/IceEntropy/SurfaceAssembly.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.SurfaceBlocks

/-! Gluing a block partition. The exterior may connect to itself and
to several cubes. Complement symmetry is used only on its one-bit
averages. The test fields are applied before the wires are restored. -/

@[expose] public section
namespace DiamondDimerizationEntropy.SurfaceBlocks
open Grid3 GridIce PairGraph Finset Real Replica
noncomputable section

structure Assembly (d : ℕ) (I E K J : Type) [Fintype E] where
  bit : Sample d I E → K → Bool
  u : J → K
  v : J → K
  ports : Finset K
  wires : Finset J
  matching : Matching u v ports wires
  diff : J → Score d I
  rest : J → E → ℝ
  balanced : ∀ j ∈ wires, ∑ e, rest j e = 0
  decompose : ∀ j ∈ wires, ∀ x : Sample d I E,
    defect (bit x (u j)) (bit x (v j)) =
      diff j (values x.2 - half d I) + rest j x.1

namespace Assembly
variable {I E K J : Type} {d : ℕ} [Fintype E] (B : Assembly d I E K J)

def Closed (F : Fields d I) :=
  ∀ j ∈ B.wires, B.diff j (F - half d I) = 0

def Internal (F : Fields d I) :=
  ∀ j ∈ B.wires, (∀ e, B.rest j e = 0) → B.diff j (F - half d I) = 0

def active (x : Sample d I E) := gate B.bit B.u B.v B.wires x

def amp (A : Score d I) (x : Sample d I E) := exp (A (values x.2))

variable [Fintype I] [DecidableEq I]

def cert (A : Score d I) := Positive B.bit (amp A) B.ports

def Z (A : Score d I) := ∑ x : Sample d I E, amp A x * B.active x

def background (_ : Assembly d I E K J) :=
  log (Fintype.card E) + ∑ _i : I, vol d * bulkP 0

def loss := B.wires.card * log 2

private theorem priced {F : Fields d I} {H : I → ℝ} (h : Rate F H)
    (c : B.Closed F) (A : Score d I) (t : J → ℝ) :
    Fintype.card E * exp ((∑ i, H i) + A F) ≤
    ∑ x, amp A x * exp (Replica.shift B.bit B.u B.v B.wires t x) := by
  let L := ∑ j ∈ B.wires, t j • B.diff j
  let q := fun e => ∑ j ∈ B.wires, t j * B.rest j e
  have zero : ∑ e, q e = 0 := by
    unfold q
    rw [sum_comm]
    exact sum_eq_zero fun j hj => by rw [← mul_sum,B.balanced j hj,mul_zero]
  have rewrite (x : Sample d I E) : Replica.shift B.bit B.u B.v B.wires t x =
      L (values x.2) - L F + q x.1 := by
    simp only [Replica.shift,L,q,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have e := c j hj
    rw [map_sub,sub_eq_zero] at e
    rw [B.decompose j hj x,map_sub,e]
    ring
  have lower := h.lower (A+L) q zero
  calc
    _ = Fintype.card E * exp ((∑ i, H i) + (A+L) F) * exp (-L F) := by
      rw [mul_assoc,← exp_add,LinearMap.add_apply]
      ring_nf
    _ ≤ uncut (A+L) q * exp (-L F) :=
      mul_le_mul_of_nonneg_right lower (exp_pos _).le
    _ = _ := by
      rw [uncut,sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [rewrite,amp,← exp_add,← exp_add,LinearMap.add_apply]
      ring_nf

theorem lower_exp {F : Fields d I} {H : I → ℝ} (h : Rate F H)
    (c : B.Closed F) {A : Score d I} (p : B.cert A) :
    Fintype.card E * exp ((∑ i, H i) + A F) ≤ 2^B.wires.card * B.Z A :=
  B.matching.dual p (fun _ => (exp_pos _).le) (B.priced h c A)

variable [Nonempty E]

theorem positive {A : Score d I} (p : B.cert A) : 0 < B.Z A := by
  have h := B.lower_exp half_rate (fun _ _ => by rw [sub_self,map_zero]) p
  have pe : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact pos_of_mul_pos_right ((mul_pos pe (exp_pos _)).trans_le h) (by positivity)

theorem lower {F : Fields d I} {H : I → ℝ} (h : Rate F H)
    (c : B.Closed F) {A : Score d I} (p : B.cert A) :
    log (Fintype.card E) + (∑ i, H i) + A F - B.loss ≤ log (B.Z A) := by
  have pe : 0 < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have q := log_le_log (mul_pos pe (exp_pos _)) (B.lower_exp h c p)
  rw [log_mul pe.ne' (exp_pos _).ne',log_exp,log_mul (by positivity) (B.positive p).ne',
    log_pow] at q
  unfold loss
  linarith only [q]

end Assembly
end
end DiamondDimerizationEntropy.SurfaceBlocks
