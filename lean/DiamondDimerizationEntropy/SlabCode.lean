module

public import DiamondDimerizationEntropy.OpenWord
public import DiamondDimerizationEntropy.AxisTiling

/-! Cutting a periodic homogeneous stack into consecutive slabs. -/

@[expose] public section
namespace DiamondDimerizationEntropy.OpenSheets
open Layers OpenRouting ClosedIce Finset
noncomputable section

variable {Q : Type} {r m : ℕ}

abbrev height (r m : ℕ) := (r+1)*(m+1)
abbrev stack (q : Offsets Q) (r m : ℕ) : Routing (Fin (height r m) × Q) :=
  route (finRotate _) (fun _ => q)

def level (i : Fin (r+1)) (k : Fin (m+1)) : Fin (height r m) := finProdFinEquiv (i,k)

theorem step_level (i : Fin (r+1)) (k : Fin m) :
    finRotate _ (level i k.castSucc) = level i k.succ := by
  apply (AxisTiling.tiles (r+1) (m+1)).injective
  have e (j : Fin (m+1)) : AxisTiling.tiles (r+1) (m+1) (level i j) = (i,j) :=
    finProdFinEquiv.symm_apply_apply _
  rw [AxisTiling.tiles_rotate _ (by rw [e]; exact Nat.succ_lt_succ k.isLt),e,e]
  exact congrArg (Prod.mk i) (show finRotate _ k.castSucc = k.succ from finRotate_of_lt k.isLt)

theorem end_level (i : Fin (r+1)) (m : ℕ) :
    finRotate _ (level i (Fin.last m)) = level (finRotate _ i) (0 : Fin (m+1)) := by
  cases i using Fin.lastCases with
  | last =>
    have top : (level (Fin.last r) (Fin.last m)).val + 1 = height r m := by
      change m + (m+1)*r + 1 = (r+1)*(m+1)
      ring
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add,Fin.val_one',finRotate_last]
    change (_ + 1 % height r m) % height r m = 0 + (m+1)*0
    rw [Nat.add_mod_mod,top,Nat.mod_self,mul_zero,zero_add]
  | cast j =>
    have hi := (level j.succ (0 : Fin (m+1))).isLt
    change 0 + (m+1)*(j.val+1) < height r m at hi
    have h : (level j.castSucc (Fin.last m)).val + 1 < height r m := by
      change m+(m+1)*j.val+1 < height r m
      rw [← show 0 + (m+1)*(j.val+1) = m+(m+1)*j.val+1 by ring]
      exact hi
    have eq : finRotate (r+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [eq]
    apply Fin.ext
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt h]
    change m+(m+1)*j.val+1 = 0+(m+1)*(j.val+1)
    ring

theorem cross_stack (q : Offsets Q) (k : Fin (height r m)) (p : Q) (j : Fin 3) :
    stack q r m ((k,p),j.succ) = ((k,q j p),j.succ) := by simp [stack,route]

theorem rise_stack (q : Offsets Q) (k : Fin (height r m)) (p : Q) :
    stack q r m ((k,p),0) = ((finRotate _ k,p),0) := by simp [stack,route]

variable [Fintype Q] [DecidableEq Q] (q : Offsets Q)

def chunk (x : Full (stack q r m)) (i : Fin (r+1)) : Slab q m :=
  ⟨fun a => x.val ((level i a.1.1,a.1.2),a.2),fun _ => x.property.1 _,by
    rintro ⟨⟨k,p⟩,j⟩ hj
    have h := x.property.2 ((level i k,p),j) (mem_univ _)
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.lastCases with
      | last => exact ((closing p _).mp hj (mem_univ _)).elim
      | cast k =>
        rw [Linked,rise_stack,step_level] at h
        rw [Linked,successor]
        exact h
    | succ j =>
      rw [Linked,cross_stack] at h
      rw [Linked,across]
      exact h⟩

def code (r m : ℕ) :
    FiniteLaw.Code (Full (stack q r m)) (Slab q m) (Mask Q) (enter q m) (exit q m) r where
  slab := chunk q
  injective := by
    intro x y h
    apply Subtype.ext
    funext a
    rcases a with ⟨⟨k,p⟩,s⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := r+1) (n := m+1)).surjective k
    exact congrFun (congrArg (fun z : Slab q m => z.val) (congrFun h i)) ((j,p),s)
  rotate := by
    intro x i
    funext p
    have h := x.property.2 ((level i (Fin.last m),p),0) (mem_univ _)
    rw [Linked,rise_stack,end_level] at h
    exact h.symm

end
end DiamondDimerizationEntropy.OpenSheets
