module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PrismRate.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PrismFill

/-! Sum the block estimates over raw cells. A lower test can ignore
an exceptional collar by charging it the full central entropy. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Prism
open Grid3 OpenRouting Finset SurfaceBlocks
open PairGraph (domain Tilt entropy vol bulkP uniform_recovery vol_pos blockMean)
noncomputable section
variable {d R T : ℕ} {σ : ℕ → Bool}
  {A : Rows}

def reward (W : ℕ) (g : Raw → ℝ) (A : Rows) :=
  ∑ p ∈ square W, g p * bottom A p

def total (H W : ℕ) (f : ℕ → Raw → ℝ) := ∑ k ∈ range H, ∑ p ∈ square W, f k p

def charge (a : Tilt) := bulkP 0 - entropy a

def volume (H W : ℕ) := (H:ℝ)*W*W

theorem volume_eq (T R d : ℕ) : (Fintype.card (Index T R) : ℝ) * vol d =
    volume (T*width d) (R*width d) := by
  simp [Index,volume,vol,card_cube,width]
  ring

theorem total_tiles (σ : ℕ → Bool) (T R d : ℕ) (f : ℕ → Raw → ℝ) :
    total (T*width d) (R*width d) f =
      ∑ i : Index T R, ∑ x : Tile d, f (level i x) (pos σ i x) := by
  unfold total
  rw [← sum_product',← box,
    ← image_place σ, sum_image (place_inj σ).injOn,Fintype.sum_prod_type]
  rfl

/-- The entropy we can claim at one raw cell using the whole tile. -/
def Credit (σ : ℕ → Bool) (i : Index T R) (d : ℕ) (A : Rows) (c : ℝ) :=
  c ≤ 0 ∨ ∃ a ∈ domain, ∃ q δ : ℝ, 0 < q ∧ q ≤ 1 ∧
    (∀ j, δ ≤ a j ∧ a j ≤ 1-δ) ∧
    (∀ (x : Tile d) b j, |A (level i x) (pos σ i x) b j - a j| ≤ q*δ) ∧
    c ≤ (1-q)*entropy a

def Earns (σ : ℕ → Bool) (T R d : ℕ) (A : Rows) (f : ℕ → Raw → ℝ) :=
  ∀ (i : Index T R) (x : Tile d), Credit σ i d A (bulkP 0 - f (level i x) (pos σ i x))

theorem Earns.rate {f : ℕ → Raw → ℝ} (earn : Earns σ T R d A f)
    (a : Valid σ (T*width d) (R*width d) A) (reg : Regular σ d) :
    Rate (fill σ A : Fields d (Index T R))
      (fun i => ∑ x : Tile d, (bulkP 0 - f (level i x) (pos σ i x))) := by
  intro i L
  let c := fun x : Tile d => bulkP 0 - f (level i x) (pos σ i x)
  have hf := a.feasible reg i
  have ub (x : Tile d) :
      vol d * c x + L (fill σ A i) ≤ PairGraph.logBlock L := by
    rcases earn i x with e|⟨v,hv,q,δ,hq,hq',gap,near,le⟩
    · exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
        (vol_pos d).le e)).trans (hf.price L)
    have bound (z : GridIce.Bond GridIce.diamond (cube 0 d)) :
        |fill σ A i z - v z.val.2| ≤ q*δ := by
      obtain ⟨y,b,eq⟩ := endpoint z
      rw [← show A (level i y) (pos σ i y) b z.val.2 = fill σ A i z from
        (a.fill_at reg i y b _).symm.trans (congrArg (fill σ A i) eq)]
      exact near y b z.val.2
    refine le_trans (add_le_add_left ?_ _) (uniform_recovery hv hq hq' gap hf bound L)
    rw [mul_left_comm (1-q)]
    exact mul_le_mul_of_nonneg_left le (vol_pos d).le
  have agg := sum_le_sum (s := univ) fun x _ => ub x
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,card_univ,Fintype.card_coe,
    nsmul_eq_mul,nsmul_eq_mul] at agg
  exact le_of_mul_le_mul_left (by rw [mul_add]; exact agg) (vol_pos d)

def Averaged (σ : ℕ → Bool) (T R d : ℕ) (A : Rows) (B : ℕ → Raw → Tilt) :=
  ∀ (i : Index T R) (x : Tile d), B (level i x) (pos σ i x) =
    fun j => (∑ y : Tile d, A (level i y) (pos σ i y) false j) / vol d

theorem spread (σ : ℕ → Bool) (m : Index T R → Tilt) (d : ℕ) :
    ∃ B : ℕ → Raw → Tilt, ∀ (i : Index T R) (x : Tile d), B (level i x) (pos σ i x) = m i := by
  classical
  let g := place (T := T) (R := R) (d := d) σ
  refine ⟨fun k p => if h : ∃ z, g z = (k,p) then m h.choose.1 else 0,?_⟩
  intro i x
  have hit : ∃ z, g z = (level i x,pos σ i x) := ⟨(i,x),rfl⟩
  dsimp only
  rw [dite_eq_left hit,place_inj σ (show g hit.choose = g (i,x) from hit.choose_spec)]

end
end DiamondDimerizationEntropy.Prism
