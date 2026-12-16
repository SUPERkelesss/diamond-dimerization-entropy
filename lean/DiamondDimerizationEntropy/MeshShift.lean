module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshShift.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshInverse

/-! Translation invariance of averages over a raw fundamental square
and the integer shear taking each physical edge to its mesh jump. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism
open scoped BigOperators
noncomputable section

variable {P : ℕ} {f : Raw → ℝ}

private theorem stride (g : ℤ → ℝ) (e : g P = g 0) :
    (∑ i ∈ Ico (0:ℤ) P, g (i+1)) = ∑ i ∈ Ico (0:ℤ) P, g i := by
  have h := telescope 0 P g
  rw [zero_add,e,sub_self,sum_sub_distrib] at h
  exact sub_eq_zero.mp h

theorem shift_sum (h : Cycle P f) (q : Raw) :
    (∑ p ∈ square P, f (p+q)) = ∑ p ∈ square P, f p := by
  let g := fun a => ∑ p ∈ square P, f (p+a)
  have e : Cycle 1 g := by
    apply Cycle.of_axes
    intro v hv a
    have m : move 1 v a = v+a := by ext <;> simp [move,add_comm]
    rw [m]
    unfold g
    rw [square,sum_product,sum_product]
    simp only [← add_assoc]
    rcases hv with rfl|rfl
    · rw [sum_comm, sum_comm (f := fun i j => f ((i,j)+a))]
      refine sum_congr rfl fun j _ => ?_
      have b := h (1,0) ((0,j)+a)
      rw [move_add,show move P (1,0) (0,j) = ((P:ℤ),j) by simp [move]] at b
      simpa only [Prod.mk_add_mk,add_zero] using stride (fun i => f ((i,j)+a)) b
    refine sum_congr rfl fun i _ => ?_
    have b := h (0,1) ((i,0)+a)
    rw [move_add,show move P (0,1) (i,0) = (i,(P:ℤ)) by simp [move]] at b
    simpa only [Prod.mk_add_mk,add_zero] using stride (fun j => f ((i,j)+a)) b
  have eq := e q 0
  rw [show move 1 q 0 = q by ext <;> simp [move]] at eq
  simpa only [g,add_zero] using eq

theorem shift_avg (h : Cycle P f) (q : Raw) :
    (𝔼 p ∈ square P, f (p+q)) = 𝔼 p ∈ square P, f p := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,shift_sum h]

variable {G : Type} [AddCommGroup G] (x y : G)

def proj (p : Raw) : G := (p.1-p.2) • x + (p.1+p.2) • y

def drift (σ : ℕ → Bool) : ℕ → G
  | 0 => 0
  | k+1 => drift σ k + orient (σ k) y

def coord (σ : ℕ → Bool) (k : ℕ) (p : Raw) := proj x y p + drift y σ k

theorem proj_add (p q : Raw) :
    proj x y (p+q) = proj x y p + proj x y q := by
  simp only [proj,Prod.fst_add,Prod.snd_add,sub_smul,add_smul]
  abel

theorem coord_add (σ : ℕ → Bool) (k : ℕ) (p q : Raw) :
    coord x y σ k (p+q) = coord x y σ k p + proj x y q := by
  rw [coord,proj_add,coord]; abel

@[simp] theorem coord_zero (σ : ℕ → Bool) (p : Raw) : coord x y σ 0 p = proj x y p := by
  simp [coord,drift]

theorem coord_succ (σ : ℕ → Bool) (k : ℕ) (p : Raw) :
    coord x y σ (k+1) p = coord x y σ k p + orient (σ k) y := by
  rw [coord,drift,coord,add_assoc]

theorem coord_edge (σ : ℕ → Bool) (k : ℕ) (p : Raw) (i : Fin 3) :
    coord x y σ k (p+hop (σ k) i) = coord x y σ (k+1) p + jump x y (σ k) i := by
  rw [coord_add,coord_succ]
  cases σ k <;> fin_cases i <;> simp [hop,sign,jump,proj] <;> abel

structure Chart (P : ℕ) : Prop where
  period : Cycle P (proj x y)
  onto : Function.Surjective (proj x y)

variable {x y}

theorem Chart.cycle (h : Chart x y P) (σ : ℕ → Bool) (k : ℕ) :
    Cycle P (coord x y σ k) := by
  intro v p
  rw [coord,h.period v p,coord]

theorem Chart.comp {E : Type*} (h : Chart x y P) (σ : ℕ → Bool) (k : ℕ) (g : G → E) :
    Cycle P (fun p => g (coord x y σ k p)) := fun v p => congrArg g (h.cycle σ k v p)

theorem Chart.mean [Fintype G] (h : Chart x y P) (hp : 0 < P)
    (σ : ℕ → Bool) (k : ℕ) (g : G → ℝ) :
    (𝔼 p ∈ square P, g (coord x y σ k p)) = 𝔼 z, g z := by
  have e (a : G) :
      (𝔼 p ∈ square P, g (coord x y σ k p + a)) = 𝔼 p ∈ square P, g (coord x y σ k p) := by
    obtain ⟨v,rfl⟩ := h.onto a
    simpa only [coord_add] using shift_avg (h.comp σ k g) v
  have t (p : Raw) :
      (𝔼 z, g (coord x y σ k p + z)) = 𝔼 z, g z :=
    Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)
  rw [← Fintype.expect_const (𝔼 p ∈ square P, g (coord x y σ k p)) (ι := G)]
  conv_lhs => arg 2; ext a; rw [← e a]
  rw [expect_comm]
  simp only [t,expect_const (square_ne hp)]

end
end DiamondDimerizationEntropy.Mesh
