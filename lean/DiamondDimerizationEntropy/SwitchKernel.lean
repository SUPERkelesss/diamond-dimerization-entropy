module

public import DiamondDimerizationEntropy.SwitchTrace
@[expose] public section
namespace DiamondDimerizationEntropy.Mesh
open Finset Prism Filter Topology
open PairGraph (bulkP)
open DiamondDimerizationEntropy.Blocks (axis)
open scoped BigOperators
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {x y : G}
  {U V : Flow G} {T N t : ℕ} {K f b g : G → ℝ} {σ τ : ℕ → Bool}
  {β r ε δ M C h D η : ℝ}

variable {L k H : ℕ}

def kernelCap (L k : ℕ) := 1 + cap L k + 2*k*cap L k

theorem cap_one (L k : ℕ) : 1 ≤ kernelCap L k := by
  unfold kernelCap cap
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem kernel_size (L : ℕ) (hk : 0 < k) (hn : k ≤ N) :
    N*(height N (L*N) (N/k)/((N/k:ℕ):ℝ)) ≤ kernelCap L k := by
  obtain ⟨u,_,_,e⟩ := radius hk hn
  have b := height_le L hk hn
  have w : 0 ≤ cap L k := by unfold cap; positivity
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr u : (0:ℝ) < ↑(N/k)),kernelCap]
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right e w,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N/k)) w,
    Nat.cast_nonneg (α:=ℝ) (N/k)]

variable [NeZero L] [NeZero N]

omit [NeZero N] in
theorem kernel_sup (L : ℕ) [NeZero L] (hk : 0 < k) (hn : k ≤ N) (p : Space L N) :
    kernel N (L*N) (N/k) p ≤ kernelCap L k := by
  have e := (kernel_bound (radius hk hn).1 N (L*N) p).2.trans (height_le L hk hn)
  exact e.trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (by unfold cap; positivity)))

omit [NeZero L] in
theorem Test.basic {f : Space L N → ℝ} (u : Test L N C (field N f)) :
    (∀ p, |f p| ≤ C) ∧ Grad (X L N) (Y L N) (C/N) f := by
  have p := res_pos N
  constructor
  · intro z
    have l := u.1 z
    rw [field,abs_mul,abs_of_pos p] at l
    exact le_of_mul_le_mul_left l p
  intro z v hv
  have l := u.2 z v hv
  rw [field,field,← mul_sub,abs_mul,abs_of_pos p] at l
  exact (le_div_iff₀' p).mpr l

theorem Test.approx {f : Space L N → ℝ} (u : Test L N C (field N f))
    (hk : 0 < k) (hn : k ≤ N) (b : (4*(↑(N/k):ℝ)+1)*C ≤ N*η) :
    Approx (kernel N (L*N) (N/k)) f η := by
  obtain ⟨z,l,_,_⟩ := radius hk hn
  have m := l.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  intro p
  refine (kernel_approx z l m u.basic.2 p).trans ?_
  have c := (abs_nonneg _).trans (u.basic.1 0)
  rw [← mul_div_assoc,div_le_iff₀ (res_pos N)]
  linarith only [b,c,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N/k)) c]

theorem Test.close {f : Space L N → ℝ} (u : Test L N C (field N f))
    (sealTop : CanSeal L H N C η) {Z : Flow (Space L N)}
    (a : Free (X L N) (Y L N) 1 σ (H*N) Z) :
    net N Z σ (H*N) f ≤ optimum N (X L N) (Y L N) σ (H*N) f + η := by
  obtain ⟨U,h,e⟩ := sealTop u a
  refine le_trans ?_ (add_le_add_left (h.le_optimum N f) η)
  rw [net_eq,net_eq,← sub_le_iff_le_add',← sub_div,div_le_iff₀ (res_pos N)]
  linarith only [e]

end
end DiamondDimerizationEntropy.Mesh
