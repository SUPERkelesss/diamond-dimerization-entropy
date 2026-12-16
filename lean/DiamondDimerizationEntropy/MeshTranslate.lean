module

/- Adapted from ice-residual-entropy/lean/IceEntropy/MeshTranslate.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.MeshStability

/-! Equivariance of the regularized problem under translations which
permute the cells. The potential may also be shifted by a constant. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (domain Tilt bulkP)
open scoped BigOperators
noncomputable section

variable {G I : Type} [AddCommGroup G] {π : G → I} {f g : G → ℝ} {U : Flow G}
  {N d T : ℕ} {x y : G} {σ : ℕ → Bool} {r C D η δ : ℝ}

def moveFlow (a : G) (U : Flow G) : Flow G where
  b k := slide a (U.b k)
  j k := slide a (U.j k)
  q k := slide a (U.q k)

theorem Sealed.move (u : Sealed x y 1 σ T U) (a : G) :
    Sealed x y 1 σ T (moveFlow a U) := by
  refine ⟨⟨?_,fun k hk p => u.ok k hk (p+a),fun p => u.base (p+a)⟩,fun p => u.top (p+a)⟩
  intro k hk p
  simp only [moveFlow,slide,diff,show p-x+a = p+a-x by abel,show p-y+a = p+a-y by abel]
  exact u.div k hk (p+a)

theorem move_move (a : G) (U : Flow G) : moveFlow a (moveFlow (-a) U) = U := by
  have e (f : G → ℝ) : slide a (slide (-a) f) = f := by funext p; simp [slide]
  simp [moveFlow,e]

variable [Fintype G] [DecidableEq I]

theorem net_move (a : G) (N : ℕ) (U : Flow G) (σ : ℕ → Bool) (T : ℕ) (f : G → ℝ) :
    net N (moveFlow a U) σ T (slide a f) = net N U σ T f := by
  have h : energy (moveFlow a U) σ T = energy U σ T :=
    sum_congr rfl fun k _ => slide_mean a (fun p => charge (U.row σ k p))
  rw [net,net,h]
  exact congrArg (· - _) (slide_mean a fun p => f p * U.b 0 p)

theorem Sealed.net_const (u : Sealed x y 1 σ T U) (N : ℕ) (f : G → ℝ) (c : ℝ) :
    net N U σ T (fun p => f p+c) = net N U σ T f := by
  simp only [net,gain,add_mul,expect_add_distrib,← mul_expect,u.mass (Nat.zero_le T),
    mul_zero,add_zero]

def Preserves (π : G → I) (a : G) := ∀ p z, π (p+a) = π (z+a) ↔ π p = π z

theorem Preserves.slide {a : G} (h : Preserves π a) (f : G → ℝ) :
    project π (Mesh.slide a f) = Mesh.slide a (project π f) := by
  funext z
  have e : cluster π (z+a) = (cluster π z).map (Equiv.addRight a).toEmbedding := by
    ext p
    rw [Finset.mem_map]
    simp only [cluster,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply,Equiv.coe_addRight]
    constructor
    · intro q
      exact ⟨p-a,(h _ _).mp (by simpa using q),sub_add_cancel p a⟩
    rintro ⟨y,e,rfl⟩
    exact (h _ _).mpr e
  simp only [project,Mesh.slide,e,expect_eq_sum_div_card,sum_map,card_map,
    Equiv.toEmbedding_apply,Equiv.coe_addRight]

theorem Wins.translate {a : G} (h : Preserves π a) (hr : 0 ≤ r)
    (b : Wins N x y σ T f (regularizer π r hr).cost U) (c : ℝ) :
    Wins N x y σ T (fun p => f (p+a)+c) (regularizer π r hr).cost (moveFlow a U) := by
  have e (V : Flow G) : (regularizer π r hr).cost ((moveFlow a V).b 0) =
      (regularizer π r hr).cost (V.b 0) := by
    simp only [regularizer_cost,moveFlow,h.slide]
    exact congrArg (r * ·) (slide_mean a fun p => (project π (V.b 0) p)^2)
  refine ⟨b.1.move a,fun V v => ?_⟩
  have t := b.2 _ (v.move (-a))
  change net N V σ T (fun p => slide a f p+c) - _ ≤ net N (moveFlow a U) σ T (fun p =>
    slide a f p+c) - _
  rw [v.net_const,(b.1.move a).net_const,net_move,e]
  rw [← net_move a N (moveFlow (-a) V) σ T f,← e (moveFlow (-a) V)] at t
  simpa only [move_move] using t

theorem Budget.add_const (b : Budget N x y C f) (c : ℝ) :
    Budget N x y (C+|c|) (fun p => f p+c) := by
  refine ⟨fun p => (abs_add_le _ _).trans (add_le_add_left (b.size p) _),fun v hv => ?_⟩
  simp only [gap,slide,add_sub_add_right_eq_sub]
  exact (b.var v hv).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem Rules.translation [NeZero N] {s : Bool} (a : Rules N x y T (2*C+2*r*D) η)
    (h : Blocks N x y D π) (hr : 0 < r) (b : Budget N x y C f)
    (u : Wins N x y (DiamondDimerizationEntropy.Blocks.axis s) T f (regularizer π r hr.le).cost U)
    {z : G} (hz : Preserves π z) {c : ℝ} (e : Budget N x y C (fun p => f (p+z)+c))
    (hδ : 0 < δ) :
    r*δ*gap (slide z (project π (U.b 0))) (project π (U.b 0)) ≤
      2*(r*δ^2 + η + 8*r*extent f (fun p => f (p+z)+c)) := by
  rw [gap_comm,← hz.slide]
  have t := Wins.translate hz hr.le u c
  have l := a.stable h hr b e u t hδ
  exact l

end
end DiamondDimerizationEntropy.Mesh
