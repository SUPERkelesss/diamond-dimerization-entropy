module

public import DiamondDimerizationEntropy.CubeGrid

@[expose] public section
namespace DiamondDimerizationEntropy.CubicWindow
open Grid3 GridIce Honey SurfaceBlocks PairGraph OpenSheets Finset FiniteLaw
noncomputable section
variable {m n : ℕ}

open OpenRouting
abbrev Board (m n : ℕ) := countTiles n → Block m

def put (B : Board m n) : State (Site (2*m) (Layer m n)) := fun a k =>
  let u := (strand m n).symm a.1.2.1
  let v := (strand m n).symm a.1.2.2
  bit (B (u.1,v.1)) u.2 v.2 a.1.1 a.2 (link.symm k)

theorem put_bit (B : Board m n) (i : countTiles n) (x y z : Side m) (t : Bool) (k : Fin 4) :
    put B ((z,pos i x y),t) (link k) = bit (B i) x y z t k := by
  simp [put,pos]

theorem put_step (a : Sheet m n) (B : Board m n)
    (e : ∀ i, wall (B i) = wall (read i a))
    (i : countTiles n) (x y z : Side m) (k : Fin 3) :
    put B ((z,pos i x y),false) k.succ =
      put B ((z,shift m n k (pos i x y)),true) k.succ := by
  fin_cases k
  · change put B _ (link 0) = put B ((z,shift m n 0 (pos i x y)),true) (link 0)
    rw [flat]
    rw [put_bit,put_bit,(inside _).stay]
  · change put B _ (link 1) = put B ((z,shift m n 1 (pos i x y)),true) (link 1)
    cases x using Fin.lastCases with
    | cast x => rw [alongX,put_bit,put_bit,(inside _).east]
    | last =>
      rw [acrossX,put_bit,put_bit]
      let j : countTiles n := (finRotate _ i.1,i.2)
      have u : bit (B i) (Fin.last _) y z false 1 =
          bit (read i a) (Fin.last _) y z false 1 := congrFun (e i) (2,y,z)
      have v : bit (B j) 0 y z true 1 =
          bit (read j a) 0 y z true 1 := congrFun (e j) (1,y,z)
      rw [u,v,bit_read,bit_read]
      have h := step a (pos i (Fin.last _) y) z 1
      rw [acrossX] at h
      exact h
  · change put B _ (link 2) = put B ((z,shift m n 2 (pos i x y)),true) (link 2)
    cases y using Fin.lastCases with
    | cast y => rw [alongY,put_bit,put_bit,(inside _).north]
    | last =>
      rw [acrossY,put_bit,put_bit]
      let j : countTiles n := (i.1,finRotate _ i.2)
      have u : bit (B i) x (Fin.last _) z false 2 =
          bit (read i a) x (Fin.last _) z false 2 := congrFun (e i) (4,x,z)
      have v : bit (B j) x 0 z true 2 =
          bit (read j a) x 0 z true 2 := congrFun (e j) (3,x,z)
      rw [u,v,bit_read,bit_read]
      have h := step a (pos i x (Fin.last _)) z 2
      rw [acrossY] at h
      exact h

theorem paste (a : Sheet m n) (B : Board m n)
    (e : ∀ i, wall (B i) = wall (read i a)) :
    ∃ b : Sheet m n, (∀ i, read i b = B i) ∧ exit _ _ b = exit _ _ a := by
  have ok : OpenRouting.Legal (graph (n:=2*m) (fun _ => shift m n)) (wired _ univ) (put B) := by
    constructor
    · rintro ⟨⟨z,p⟩,t⟩
      obtain ⟨i,x,y,rfl⟩ := pos_surj p
      unfold total
      rw [← Equiv.sum_comp link]
      simp only [put_bit]
      exact (inside _).total_one _ _ _ _
    rintro ⟨⟨z,p⟩,k⟩ hk
    obtain ⟨i,x,y,rfl⟩ := pos_surj p
    cases k using Fin.cases with
    | zero =>
      cases z using Fin.lastCases with
      | last => exact ((closing _ _).mp hk (mem_univ _)).elim
      | cast z =>
        rw [Linked,successor]
        change put B ((z.castSucc,pos i x y),false) (link 3) =
          put B ((z.succ,pos i x y),true) (link 3)
        rw [put_bit,put_bit,(inside _).up]
    | succ k =>
      rw [Linked,across]
      exact put_step a B e i x y z k
  let b : Sheet m n := ⟨put B,ok⟩
  refine ⟨b,?_,?_⟩
  · intro i
    apply bit_inj
    rw [bit_read]
    funext x y z t k
    exact put_bit B i x y z t k
  funext p
  obtain ⟨i,x,y,rfl⟩ := pos_surj p
  have h : bit (B i) x y (Fin.last _) false 3 =
      bit (read i a) x y (Fin.last _) false 3 := congrFun (e i) (0,x,y)
  rw [bit_read] at h
  exact (put_bit B i x y (Fin.last _) false 3).trans h

def tiles (m n : ℕ) :
    Tiling (enter (shift m n) (2*m)) (exit (shift m n) (2*m)) (P m) (countTiles n) where
  read := read
  unique a b e := by
    apply Subtype.ext
    funext u k
    rcases u with ⟨⟨z,p⟩,t⟩
    obtain ⟨i,x,y,rfl⟩ := pos_surj p
    obtain ⟨j,rfl⟩ := link.surjective k
    have h := congrArg bit (e i)
    rw [bit_read,bit_read] at h
    exact congrArg (fun v : View m => v x y z t j) h
  aligned a b := by
    constructor
    · intro h i
      funext p
      rcases p with ⟨x,y⟩
      change bit (read i a) x y 0 true 3 = bit (read i b) x y 0 true 3
      rw [bit_read,bit_read]
      exact congrFun h (pos i x y)
    · intro h
      funext p
      obtain ⟨i,x,y,rfl⟩ := pos_surj p
      have e : bit (read i a) x y 0 true 3 = bit (read i b) x y 0 true 3 :=
        congrFun (h i) (x,y)
      rw [bit_read,bit_read] at e
      exact e
  replace i a l e := by
    let B : Board m n := fun j => if j = i then l else read j a
    have h : ∀ j, wall (B j) = wall (read j a) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa [B,P] using e
      simp [B,hj]
    obtain ⟨b,f,g⟩ := paste a B h
    exact ⟨b,by simp [f,B],g,fun j hj => by simp [f,B,hj]⟩

end
end DiamondDimerizationEntropy.CubicWindow
