module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairPaint.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairArc
public import DiamondDimerizationEntropy.PairLevel

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

variable (σ : Stack) (D : Finset Cell)

theorem lit_level (z : Pair) (v : Node) :
    lit (row σ z.level v) = active (row σ z.x v) (row σ z.y v) :=
  mixed_active (row σ z.x v) (row σ z.y v)

theorem Good.routing {z : Pair} (h : Good σ D z) : Routing σ D z.level z.d := by
  refine ⟨fun v hv => ?_, h.labels.2⟩
  rw [lit_level]
  exact (h.labels.1 v hv).1

theorem Good.painted {z : Pair} (h : Good σ D z) : Painted σ D z.level z.d z.x := by
  apply (paint_iff σ D (h.routing σ D) _).mpr
  intro v hv
  rw [lit_level]
  exact (h.labels.1 v hv).2

def assemble (q : Double) (d : Labels) (b : Bits) : Pair :=
  ⟨fun e => splitBit (q e) (b e), fun e => splitBit (q e) (!(b e)), d⟩

theorem assemble_level (q : Double) (d : Labels) (b : Bits) :
    (assemble q d b).level = q :=
  funext fun e => mixed_split (q e) (b e)

theorem assemble_good {q : Double} {d : Labels} {b : Bits}
    (g : Balanced σ D q) (r : Routing σ D q d) (p : Painted σ D q d b) :
    Good σ D (assemble q d b) := by
  have ok (v : Node) (hv : v ∈ nodes D) := split_ok (row σ q v) (g.1 v hv)
    (d v) (r.1 v hv) (row σ b v) ((paint_iff σ D r b).mp p v hv)
  refine ⟨⟨fun v hv => (ok v hv).1, ?_⟩, ⟨fun v hv => (ok v hv).2.1, ?_⟩,
    ⟨fun v hv => (ok v hv).2.2, r.2⟩⟩ <;> intro e he <;> simp [assemble,g.2 e he,splitBit]

end DiamondDimerizationEntropy.PairGraph
