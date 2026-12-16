module

/- Adapted from ice-residual-entropy/lean/IceEntropy/FlowAnnulus.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.FlowAbrupt

/-! A cut certificate for two arbitrary flows and constant capacity.
The only test of the transition region is its discrepancy on sets with
perimeter at most a surface-order budget. -/

@[expose] public section
namespace DiamondDimerizationEntropy.FlowHall
open Finset
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (l r : E → V)

def err (u : V → ℝ) (q : E → ℝ) (S : Finset V) :=
  ∑ e, if r e ∈ S then (u (r e)-u (l e))*q e else 0

structure Annulus (I J D K O : Finset V) (u v : V → ℝ) (k n : ℕ) : Prop where
  ij : I ⊆ J
  jd : J ⊆ D
  dk : D ⊆ K
  ko : K ⊆ O
  inLo : 0 ≤ u
  inHi : u ≤ 1
  outLo : 0 ≤ v
  outHi : v ≤ 1
  full : ∀ x ∈ I, u x = 1
  vanish : ∀ x ∉ J, u x = 0
  start : ∀ x ∈ K, v x = 0
  final : ∀ x ∉ O, v x = 1
  geometry : Band l r D (between l J K) k n
  positive : 1 ≤ k

structure Targets (b : V → ℝ) (h f g : E → ℝ) (c δ : ℝ) (k : ℕ) : Prop where
  hp : 0 < δ
  hc : 0 ≤ c
  first : div l r f = b
  second : div l r g = b
  refFlow : div l r h = b
  left : 0 ≤ f
  left' : ∀ e, f e ≤ c
  right : 0 ≤ g
  right' : ∀ e, g e ≤ c
  strict : ∀ e, δ ≤ h e ∧ h e + δ ≤ c
  wide : c ≤ k*δ

variable {I J D K O : Finset V} {k n : ℕ} {u v : V → ℝ} {b : V → ℝ} {h f g : E → ℝ}
    {c δ C : ℝ}

theorem Annulus.join (a : Annulus l r I J D K O u v k n) (p : Targets l r b h f g c δ k) :
    Join l r b (pin l I O f g 0) (pin l I O f g c) h f g D (between l J K) δ k n := by
  refine ⟨pin_mono l I O f g p.hc,p.first,p.second,p.refFlow,?_,?_,?_,p.hp,a.positive,a.geometry⟩
  · intro e he
    by_cases hi : l e ∈ I
    · simp [pin,hi]
    simp only [pin,hi,a.ko (a.dk he),ite_true,ite_false]
    exact ⟨p.left e,p.left' e⟩
  · intro e he
    have hi : l e ∉ I := fun i => he (a.jd (a.ij i))
    by_cases ho : l e ∈ O
    · simp only [pin,hi,ho,ite_true,ite_false]
      exact ⟨p.right e,p.right' e⟩
    · simp [pin,hi,ho]
  · intro e he
    obtain ⟨x,y⟩ := (mem_filter.mp he).2
    have m : e ∈ between l I O :=
      mem_filter.mpr ⟨mem_univ _,fun i => x (a.ij i),a.ko y⟩
    rw [margin,pin_free l f g 0 m,pin_free l f g c m,zero_add,sub_zero]
    exact ⟨(p.strict e).1,(p.strict e).2,p.wide⟩

theorem Annulus.estimate (a : Annulus l r I J D K O u v k n) (p : Targets l r b h f g c δ k)
    (hb : ((border l r I).card + ((border l r O).card:ℝ))*c ≤ C)
    (bound : ∀ S, δ*((border l r S ∩ between l I O).card:ℝ) ≤ C →
      (|err l r u (f-h) S| + |err l r v (g-h) S|)*factor k ≤ δ*((n:ℝ)+1)^2) :
    Estimate l r b (pin l I O f g 0) (pin l I O f g c)
      (mix l h f g (ind I) (fun x => 1-ind O x)) (mix l h f g u v)
      (between l I O) (between l J K) δ C k n := by
  have io := a.ij.trans (a.jd.trans (a.dk.trans a.ko))
  have lo : 0 ≤ h := fun e => p.hp.le.trans (p.strict e).1
  have hi (e) : h e ≤ c := (le_add_of_nonneg_right p.hp.le).trans (p.strict e).2
  have A := pin_mix l (I := I) (O := O) (u := ind I) (v := fun x => 1-ind O x)
    lo hi p.left p.left' p.right p.right' (fun x => by change (0:ℝ) ≤ ind I x; unfold ind; split <;> norm_num)
    (fun x => by change (0:ℝ) ≤ 1 - ind O x; unfold ind; split <;> norm_num)
    (fun x => by
      change ind I x + (1-ind O x) ≤ 1
      by_cases hx : x ∈ I
      · simp [ind,hx,io hx]
      · unfold ind; split_ifs <;> simp_all only [sub_zero,zero_add,sub_self,le_refl,zero_le_one])
    (fun x hx => by simp [ind,hx]) (fun x hx => by simp [ind,hx])
  have B := pin_mix l lo hi p.left p.left' p.right p.right' a.inLo a.outLo
    (fun x => by
      change u x + v x ≤ 1
      by_cases hx : x ∈ J
      · rw [a.start x (a.dk (a.jd hx)),add_zero]
        exact a.inHi x
      · rw [a.vanish x hx,zero_add]
        exact a.outHi x) a.full a.final
  refine ⟨A.1,A.2,?_,?_,B.1,B.2,?_,?_⟩
  · intro e he
    obtain ⟨i,o⟩ := (mem_filter.mp he).2
    simpa [pin,mix,ind,i,o] using p.strict e
  · intro S
    apply le_trans _ hb
    apply sharp_error l r p.refFlow p.first p.second
    · intro e
      exact abs_le.mpr ⟨by linarith [show 0 ≤ f e from p.left e,hi e],
        by linarith [p.left' e,show 0 ≤ h e from lo e]⟩
    · intro e
      exact abs_le.mpr ⟨by linarith [show 0 ≤ g e from p.right e,hi e],
        by linarith [p.right' e,show 0 ≤ h e from lo e]⟩
  · intro e he
    obtain ⟨j,q⟩ := (mem_filter.mp he).2
    have i : l e ∉ I := fun hi => j (a.ij hi)
    simpa [pin,mix,a.vanish _ j,a.start _ q,i,a.ko q] using p.strict e
  · intro S hs
    have es : residual l r b (mix l h f g u v) S = err l r u (f-h) S + err l r v (g-h) S := by
      unfold residual err
      rw [mix_error l r _ _ S p.refFlow p.first p.second,← sum_add_distrib]
      exact sum_congr rfl fun e _ => by simp only [Pi.sub_apply]; split <;> simp
    rw [es]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by unfold factor; positivity)) (bound S hs)
    rw [neg_add]
    exact add_le_add (neg_le_abs _) (neg_le_abs _)

end

end DiamondDimerizationEntropy.FlowHall
