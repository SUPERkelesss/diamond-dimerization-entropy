module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairPolicy.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairActivity
public import DiamondDimerizationEntropy.PairTilt
public import DiamondDimerizationEntropy.PairArchive
public import DiamondDimerizationEntropy.EditBound

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset
noncomputable section
variable (σ : Stack) (D : Finset Cell)

def Near (o : Cell) (r : ℕ) (z w : Pair) : Prop :=
  (∀ e : Wire, e.1 ∈ cube o r → z.level e = w.level e) ∧
  (∀ v : Node, v.1 ∈ cube o r → z.d v = w.d v)

def Local (r : ℕ) (E : Cell → Twins σ D → Prop) : Prop :=
  ∀ i z w, Near i r z.val w.val → (E i z ↔ E i w)

def award (h : Tilt) (m : ℕ) := Real.log (1+(2*(fee h m*Fintype.card (Archive m)))⁻¹)

theorem award_pos (h : Tilt) (m : ℕ) : 0 < award h m := by
  have a := fee_pos h m
  have c : 0 < Fintype.card (Archive m) := Fintype.card_pos
  unfold award
  apply Real.log_pos
  simpa using (show 0 < (2*(fee h m*Fintype.card (Archive m)))⁻¹ by positivity)

theorem policy {r m : ℕ} (mr : m ≤ r) (S : Finset Cell) {f g h : Tilt} {ε : ℝ}
    (nf : ∀ i, |f i-h i| ≤ ε) (ng : ∀ i, |g i-h i| ≤ ε)
    (E A : Cell → Twins σ D → Prop) [∀ i, DecidablePred (E i)] [∀ i, DecidablePred (A i)]
    (el : Local σ D r E) (al : Local σ D r A)
    (map : ∀ i ∈ S, ∀ z, E i z → ∃ w, A i w ∧ SameFar i m z.val w.val ∧
      Retained σ D i m z.val w.val) :
    award h m * (∑ i ∈ S, LocalEdit.freq (pairLaw σ D f g) (E i)) -
      Real.log 2 * (∑ i ∈ S, LocalEdit.freq (pairLaw σ D f g) (A i)) ≤
        (2*(r:ℝ)+1)^3*(16*ε*D.card) := by
  refine LocalEdit.bound (Λ := Archive m) (pairLaw σ D f g)
    (fun z => joint D h h z.val) E A (fun z => (pairLaw_pos σ D f g z).le)
    (sum_pairLaw σ D f g) (fun _ => (Real.exp_pos _).le)
    (by rw [sum_joint]; exact ratio_pos σ D h h)
    (dominates σ D nf ng) (fee_pos h m) ?_
  intro i hi
  choose w a s t using fun z : {x // E i x} => map i hi z.val z.property
  refine ⟨⟨fun z => (w z,record i m z.val.val), ?_, a,
    fun z => same_far_activity D h (s z), ?_⟩⟩
  · intro z z' eq
    obtain ⟨e,q⟩ := Prod.mk.inj eq
    have s' := s z'
    have t' := t z'
    rw [← e] at s' t'
    exact Subtype.ext (Subtype.ext (archive_inj σ D z.val.property z'.val.property
      (s z) s' (t z) t' q))
  intro j _ dis z
  have far (x : Cell) (hx : x ∈ cube j r) : x ∉ cube i m :=
    fun v => disjoint_left.mp dis (cube_mono i mr v) hx
  have near : Near j r z.val.val (w z).val :=
    ⟨fun e he => (s z).1 _ (far _ he),fun v hv => (s z).2 _ (far _ hv)⟩
  exact ⟨el j _ _ near,al j _ _ near⟩
end

end DiamondDimerizationEntropy.PairGraph
