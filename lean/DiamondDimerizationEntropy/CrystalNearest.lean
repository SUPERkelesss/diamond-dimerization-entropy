module

public import DiamondDimerizationEntropy.CrystalGeometry
import Mathlib.Tactic.FinCases

/-! Exact nearest-neighbour characterization before taking any quotient. -/

@[expose] public section
namespace DiamondDimerizationEntropy.Crystal
open Grid3 PhysicalBoxes Translation
noncomputable section

variable {T : Type} {S : Geometry T} {P : Pattern T} (h : Realizes S P)
  (x y : Cell) (d t : T)

include h in
theorem same_color (s : Bool)
    (b : distance27 S (s,x,d) (s,y,t) ≤ 27) : (x,d) = (y,t) := by
  simp only [distance27,position] at b
  obtain ⟨i,j,k,l,r,u⟩ := small b
  have m : S.layer y.2.2 t = S.layer x.2.2 d := by omega
  rw [m] at i j k l
  obtain ⟨z,a⟩ := h.inj m
  have u₁ : x.1 = y.1 := by omega
  have u₂ : x.2.1 = y.2.1 := by omega
  exact Prod.ext (Prod.ext u₁ (Prod.ext u₂ z.symm)) a.symm

theorem distance_VU :
    distance27 S (false,x,d) (true,y,t) =
    form (3*(y.1-x.1) + S.registry (S.layer y.2.2 t) - S.registry (S.layer x.2.2 d+1))
      (3*(y.2.1-x.2.1) + S.registry (S.layer y.2.2 t) - S.registry (S.layer x.2.2 d+1))
      (4*(S.layer y.2.2 t-S.layer x.2.2 d)-1) := by
  simp [distance27,position]
  congr 1 <;> ring

theorem next_delta : delta P d 0 = (0,0,bump P d) := by
  cases e : P.carry d <;> simp [delta,bump,e,e3]; rfl

theorem first_delta : delta P d 2 = (sign P d,0,0) := by
  cases e : P.sign d <;> simp [delta,sign,e,e1]

theorem second_delta : delta P d 3 = (0,sign P d,0) := by
  cases e : P.sign d <;> simp [delta,sign,e,e2]

include h in
theorem exact_length (k : Fin 4) :
    distance27 S (false,x,d) (true,x + delta P d k,phase P k d) = 27 := by
  rw [distance_VU]
  fin_cases k
  · simp [next_delta,Translation.phase,h.next,form]
  all_goals
    simp [first_delta,second_delta,show delta P d 1 = 0 from rfl,Translation.phase,h.step]
    cases e : P.sign d <;> simp [sign,e,form] <;> ring

include h in
theorem no_other (b : distance27 S (false,x,d) (true,y,t) ≤ 27) :
    ∃ k, y = x + delta P d k ∧ t = phase P k d := by
  rw [distance_VU] at b
  obtain ⟨i,j,k,l,r,u⟩ := small b
  have a : S.layer y.2.2 t = S.layer x.2.2 d + 1 ∨
      S.layer y.2.2 t = S.layer x.2.2 d := by omega
  rcases a with m|m
  · obtain ⟨z,q⟩ := h.inj (m.trans (h.next _ _).symm)
    rw [m] at i j k l
    refine ⟨0,?_,q⟩
    rw [next_delta,Prod.ext_iff,Prod.ext_iff]
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  obtain ⟨z,q⟩ := h.inj m
  rw [m,h.step] at b
  simp only [sub_self,mul_zero,zero_sub,← sub_sub] at b
  have b' : form (3*(y.1-x.1)-sign P d) (3*(y.2.1-x.2.1)-sign P d) (-1) ≤ 27 := by
    convert b using 2 <;> ring
  have hs : sign P d = 1 ∨ sign P d = -1 := by unfold sign; split <;> simp
  rcases triangular hs b' with h₁|h₂|h₃
  · refine ⟨1,?_,q⟩
    rw [show delta P d 1 = 0 from rfl,add_zero]
    exact Prod.ext (by omega) (Prod.ext (by omega) z)
  · refine ⟨2,?_,q⟩
    rw [first_delta,Prod.ext_iff,Prod.ext_iff]
    simp only [Prod.fst_add,Prod.snd_add]
    omega
  refine ⟨3,?_,q⟩
  rw [second_delta,Prod.ext_iff,Prod.ext_iff]
  simp only [Prod.fst_add,Prod.snd_add]
  omega

include h in
theorem opposite :
    (nearest S).Adj (false,x,d) (true,y,t) ↔
      ∃ k, y = x + delta P d k ∧ t = phase P k d := by
  refine ⟨fun e => no_other h x y d t e.2,?_⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨by simp,(exact_length h x d k).le⟩

include h in
theorem separation (a b : Atoms T) (ne : a ≠ b) : 27 ≤ distance27 S a b := by
  by_contra! le
  rcases a with ⟨s,x,d⟩
  rcases b with ⟨u,y,t⟩
  cases s <;> cases u
  · exact ne (congrArg (Prod.mk false) (same_color h x y d t _ le.le))
  · obtain ⟨k,rfl,rfl⟩ := no_other h x y d t le.le
    exact le.ne (exact_length h x d k)
  · rw [symmetric] at le
    obtain ⟨k,rfl,rfl⟩ := no_other h y x t d le.le
    exact le.ne (exact_length h y t k)
  exact ne (congrArg (Prod.mk true) (same_color h x y d t _ le.le))

end
end DiamondDimerizationEntropy.Crystal
