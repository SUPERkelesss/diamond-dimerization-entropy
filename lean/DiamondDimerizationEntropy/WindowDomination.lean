module

public import DiamondDimerizationEntropy.EnclosingCube

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting CayleyCut Filter ThermodynamicLimit

def compatible (e : Wall m) : Finset (Block (large m)) :=
  univ.filter fun X => wall (trim X) = e

def loss (m : ℕ) : ℝ :=
  (Fintype.card (Wall m) : ℝ) * CayleyCut.cost (6*W (large m)^2)

def Good (e : Wall m) : Prop :=
  (Fintype.card (Block (large m)) : ℝ) ≤ loss m * (compatible e).card

def expense (m : ℕ) : ℝ :=
  2 * (Fintype.card (Wall m) : ℝ)^2 * Fintype.card (Face m) * CayleyCut.cost (12*W m^2)

def law (m n : ℕ) := (code (shift m n) n (2*m)).law

theorem combine (f : Sheet m n → ℝ) (u v : ℝ) (h : ∀ j : Index n,
    u * (∑ a : Sample m n, f (chunk _ a j)) ≤ Fintype.card (Sample m n) * v) :
    u * (law m n).avg f ≤ v := by
  have pos : 0 < (Fintype.card (Sample m n) : ℝ) * ((n:ℝ)+1) := by positivity
  rw [law,Code.avg_law,sum_comm,← mul_div_assoc]
  apply (div_le_iff₀ pos).mpr
  rw [mul_sum]
  have l := sum_le_sum (s:=univ) (fun j _ => h j)
  refine l.trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
theorem good_of_frequent (hn : 2 ≤ n) (i : countTiles n) {e : Wall m}
    (h : (1:ℝ)/Fintype.card (Wall m) ≤
      (law m n).avg (fun a => (P m).flag e (read i a))) : Good e := by
  let f : Block (large m) → ℝ := fun X => (P m).flag e (trim X)
  have sumf : (∑ X, f X) = (compatible e).card := by
    unfold compatible
    rw [← sum_boole]
    rfl
  have k : (Fintype.card (Block (large m)) : ℝ) *
        (law m n).avg (fun a => (P m).flag e (read i a)) ≤
      CayleyCut.cost (6*W (large m)^2) * ∑ X, f X := by
    apply combine
    intro j
    have a := (box (outer (base m i j)) (ample m hn)).single (simple m hn) f
      (fun X => by unfold f Window.flag; split <;> norm_num)
    refine le_trans (le_of_eq ?_) a
    apply congrArg (fun t => (Fintype.card (Block (large m)) : ℝ) * t)
    apply sum_congr rfl
    intro x _
    unfold f
    rw [trim_get _ _ hn,reading]
  rw [sumf] at k
  have t := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ)
    (Fintype.card (Block (large m))))).trans k
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at t
  unfold Good loss
  exact t.trans_eq (by ring)

theorem twin (hn : 2 ≤ n) (i : countTiles n) (f : Face m → ℝ) (hf : ∀ y, 0 ≤ f y) :
    Window.price (Block m) (Face m) * (law m n).avg (fun a => f (floorFace (read i a))^2) ≤
      Fintype.card (Face m) * ((CayleyCut.cost (12*W m^2) : ℝ) *
        ((P m).full f * (P m).full (turn f))) := by
  rw [Window.price,mul_comm ((_ : ℝ)^2),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply combine
  intro j
  let b := base m i j
  have q := (box b (room m n)).double (simple m hn) (box (below b) (room m n))
    (separate b hn) (fun X => f (floorFace X)) (fun Y => f (ceiling Y))
    (fun _ => hf _) (fun _ => hf _)
  simp only [joined,ceiling_sum,b,reading,← sq] at q
  exact q

theorem full_pos {f : Face m → ℝ} (hf : ∀ y, 0 < f y) : 0 < (P m).full f :=
  sum_pos (fun _ _ => hf _) univ_nonempty

/-- The consequence of a possible equality is purely finite.
The two factors on the right differ by in-plane inversion. -/
theorem finite_test (he : sIh ≤ sIc) (m : ℕ) (f : Face m → ℝ) (hf : ∀ y, 0 < f y) :
    ∃ e : Wall m, Good e ∧
      (P m).mass e f ^ 2 ≤ expense m * ((P m).full f * (P m).full (turn f)) := by
  let K := (Fintype.card (Face m) : ℝ) * ((CayleyCut.cost (12*W m^2) : ℝ) *
    ((P m).full f * (P m).full (turn f)))
  have pos : 0 < K := by
    have a := full_pos hf
    have b : 0 < (P m).full (turn f) := full_pos (fun _ => hf _)
    have c := cost_pos (12*W m^2)
    unfold K; positivity
  obtain ⟨n,hn,r⟩ := ((eventually_ge_atTop 2).and
    (selected he (W m) (2*m) (P m) f pos)).exists
  obtain ⟨i,e,h,g⟩ := r (tiles m n)
  refine ⟨e,good_of_frequent hn i h,?_⟩
  have p := g.trans (add_le_add_left (twin hn i f (fun _ => (hf _).le)) K)
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at p
  exact p.trans_eq (by unfold expense K; ring)

end
end DiamondDimerizationEntropy.CubicWindow
