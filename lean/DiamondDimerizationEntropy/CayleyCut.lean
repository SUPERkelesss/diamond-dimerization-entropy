module

public import DiamondDimerizationEntropy.CayleyHoles
@[expose] public section
namespace DiamondDimerizationEntropy.CayleyCut
open OpenRouting Rewire ClosedIce Finset Dimer
open scoped Classical
noncomputable section
variable {N : Type} [Fintype N] [DecidableEq N] [AddCommGroup N]
    {r : Routing N} {v : Fin 4 → N} {S : Finset (Slot N)}

theorem Simple.recover (h : Simple r v) {x y : Loose r S}
    (e : keep v x = keep v y) (l : left x = left y) (u : right x = right y) :
    x = y := by
  apply Subtype.ext
  funext a k
  apply Bool.eq_iff_iff.mpr
  rcases a with ⟨i,t⟩
  cases t
  · by_cases p : (i,k) ∈ S
    · have w := congrArg ((i,k) ∈ ·) l
      simpa [left,p] using w
    have w := h.toV x i k
    rw [e,h.toV] at w
    have w := w.symm
    simpa [p] using w
  by_cases p : (i-v k,k) ∈ S
  · have w := congrArg ((i-v k,k) ∈ ·) u
    simpa [right,p,h.route] using w
  have w := h.toU x i k
  rw [e,h.toU] at w
  have w := w.symm
  simpa [p] using w

def pair (x : Loose r S) := (left x,right x)

theorem Simple.fiber (h : Simple r v) (s : Finset (Slot N) × Finset (Slot N))
    (hs : s ∈ S.powerset ×ˢ S.powerset) :
    (univ.filter fun x : Loose r S => pair x = s).card ≤ S.card.factorial * Fintype.card (Full r) := by
  let I := s.1.image Prod.fst
  let J := s.2.image (fun p => (r p).1)
  have hi : I.card ≤ S.card :=
    card_image_le.trans (card_le_card (mem_powerset.mp (mem_product.mp hs).1))
  refine le_trans (b := D (G v) I J) ?_ ?_
  · apply card_le_card_of_injOn (keep v)
    · intro x hx
      obtain rfl := (mem_filter.mp hx).2.symm
      exact mem_fillings.mpr (h.legal x)
    intro x hx y hy e
    have p := ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact h.recover e (congrArg Prod.fst p) (congrArg Prod.snd p)
  rcases Nat.eq_zero_or_pos (D (G v) I J) with z|p
  · rw [z]; exact Nat.zero_le _
  exact (puncture_many (cayley_transitive _) (fun i => ⟨i,h.loop i⟩)
    h.count_pos I J (D_pos_card p)).trans (Nat.mul_le_mul (Nat.factorial_le hi) h.closed_le)

def cost (k : ℕ) := 4 ^ k * k.factorial

theorem Simple.cut (h : Simple r v) (S : Finset (Slot N)) :
    Fintype.card (Loose r S) ≤ cost S.card * Fintype.card (Full r) := by
  have a : (univ : Finset (Loose r S)).card =
      ∑ s ∈ S.powerset ×ˢ S.powerset, (univ.filter fun x : Loose r S => pair x = s).card :=
    card_eq_sum_card_fiberwise (f := pair) fun _ _ =>
      mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (filter_subset _ _)⟩
  rw [← card_univ,a]
  refine le_trans (sum_le_sum (fun s hs => h.fiber s hs)) ?_
  rw [sum_const,card_product,card_powerset,nsmul_eq_mul,Nat.cast_id,← mul_pow,cost,← Nat.mul_assoc]
  exact le_rfl

theorem cost_mono : Monotone cost := fun _ _ h =>
  Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (Nat.factorial_le h)

theorem cost_pos (k : ℕ) : 0 < cost k := Nat.mul_pos (by positivity) (Nat.factorial_pos _)

end
end DiamondDimerizationEntropy.CayleyCut
