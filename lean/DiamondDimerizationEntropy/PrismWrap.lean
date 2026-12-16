module

public import DiamondDimerizationEntropy.PrismTrim
@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Finset Filter Blocks
open PairGraph (domain Tilt)
noncomputable section
variable {H W P u v : ℕ} {c η δ : ℝ} {σ : ℕ → Bool} {A : Rows} {χ : Raw → ℝ}

def wrap (W : ℕ) (p : Raw) : Raw := (p.1 % W,p.2 % W)

theorem wrap_mem (hw : 0 < W) (p : Raw) : wrap W p ∈ square W := by
  have z : 0 < (W:ℤ) := by exact_mod_cast hw
  exact mem_square.mpr ⟨⟨Int.emod_nonneg _ z.ne',Int.emod_lt_of_pos _ z⟩,
    ⟨Int.emod_nonneg _ z.ne',Int.emod_lt_of_pos _ z⟩⟩

theorem wrap_inside {p : Raw} (h : p ∈ square W) : wrap W p = p :=
  Prod.ext (Int.emod_eq_of_lt (mem_square.mp h).1.1 (mem_square.mp h).1.2)
    (Int.emod_eq_of_lt (mem_square.mp h).2.1 (mem_square.mp h).2.2)

theorem wrap_move (v p : Raw) : wrap W (move W v p) = wrap W p := by
  ext <;> simp [wrap,move,Int.add_mul_emod_self_right]

theorem wrap_add (p z : Raw) : wrap W (wrap W p + z) = wrap W (p + z) := by
  ext <;> simp only [wrap,Prod.fst_add,Prod.snd_add] <;>
    rw [Int.add_emod,_root_.Int.emod_emod,← Int.add_emod]

theorem deep_step {p q : Raw} (hu : 0 < u) (h : Deep W u p) (e : Adj p q) : q ∈ square W := by
  rw [mem_square]
  simp only [Deep,Adj,abs_le] at h e
  omega

theorem adj_next (p : Raw) (s : Bool) (j : Fin 3) : Adj p (p + hop s j) := by
  fin_cases j <;> cases s <;> simp [Adj,hop,sign]

def wrapRows (H W : ℕ) (X : Rows) : Rows :=
  fun k p b => if k < H then X k (wrap W p) b else fun _ => 1/4

theorem on_square {k : ℕ} {p : Raw} (hk : k < H) (hp : p ∈ square W) :
    wrapRows H W A k p = A k p := by
  funext b; simp [wrapRows,hk,wrap_inside hp]

theorem wrap_torus (a : Valid σ H W A) (hw : 0 < W) (hu : 0 < u)
    (edge : ∀ p, ¬Deep W u p → ∀ k b j, A k p b j = 1/4) :
    Torus σ H W (wrapRows H W A) := by
  constructor
  · intro k p b
    unfold wrapRows
    split
    · exact a.ok _ ‹_› _ (wrap_mem hw _) _
    exact center_mem
  · intro k z p; funext b; simp only [wrapRows,wrap_move]
  · intro k hk p j
    let z := hop (σ k) j
    let q := wrap W (p+z)
    simp only [wrapRows,hk,ite_true]
    by_cases h : wrap W p + z ∈ square W
    · have eq : q = wrap W p + z := by rw [show q = _ from (wrap_add p z).symm,wrap_inside h]
      change A k _ _ _ = A k q _ _
      rw [eq]
      exact a.hor k hk _ (wrap_mem hw _) j h
    have u₁ : ¬Deep W u (wrap W p) := fun f => h (deep_step hu f (adj_next _ _ _))
    have u₂ : ¬Deep W u q := by
      intro f
      have r := deep_step hu f (adj_prev q (σ k) j)
      have e : q - z = wrap W p := by
        have b := wrap_inside r
        rw [← b,sub_eq_add_neg,show q = wrap W (p+z) from rfl,wrap_add,add_neg_cancel_right]
      have w : q = wrap W p + z := sub_eq_iff_eq_add.mp e
      exact h (w ▸ wrap_mem hw (p+z))
    exact (edge _ u₁ _ _ _).trans (edge q u₂ _ _ _).symm
  intro k hk p
  simp only [wrapRows,hk,Nat.lt_of_succ_lt hk,ite_true]
  exact a.ver _ hk _ (wrap_mem hw _)

theorem upper_clip (a : Valid σ H W A) (hw : 0 < W) (hu : 0 < u)
    {r : ℝ} (hr : 0 < r) (_hr' : r ≤ 1)
    (t : Trim W u v (1-r) η χ) (he : 0 ≤ η) (bound : 2*H*η ≤ r/4) :
    Torus σ H W (wrapRows H W (cut σ H A χ)) := by
  refine wrap_torus (cut_valid a t he bound ?_) hw hu (fun _ p => cut_off t p)
  intro k hk p hp b i w hw hw'
  have h := (a.ok k hk p hp b).1 i
  unfold shrink
  constructor <;> nlinarith [mul_nonneg hw h.1,mul_le_of_le_one_right hw h.2]

end
end DiamondDimerizationEntropy.Prism
