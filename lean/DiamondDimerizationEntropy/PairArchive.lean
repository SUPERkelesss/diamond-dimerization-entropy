module

/- Adapted from ice-residual-entropy/lean/IceEntropy/PairArchive.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.PairReplace

@[expose] public section
namespace DiamondDimerizationEntropy.PairGraph
open Grid3 GridIce Finset

abbrev Archive (m : ℕ) := ↥(cube 0 m) → Row × Row × (Bool → Fin 3)

def record (o : Cell) (m : ℕ) (z : Pair) : Archive m :=
  fun x => (fun i => z.x (o+x.val,i),fun i => z.y (o+x.val,i),fun t => z.d (o+x.val,t))

theorem archive_inj (σ : Stack) (D : Finset Cell) {z z' w : Pair} {o : Cell} {m : ℕ}
    (h : Good σ D z) (h' : Good σ D z') (s : SameFar o m z w) (s' : SameFar o m z' w)
    (r : Retained σ D o m z w) (r' : Retained σ D o m z' w)
    (e : record o m z = record o m z') : z = z' := by
  have near (x : Cell) (hx : x ∈ cube o m) :
      (∀ i, z.x (x,i) = z'.x (x,i)) ∧ (∀ i, z.y (x,i) = z'.y (x,i)) ∧
      ∀ t, z.d (x,t) = z'.d (x,t) := by
    have hx' : x-o ∈ cube 0 m := by
      simpa [mem_cube] using hx
    have eq := congrFun e ⟨x-o,hx'⟩
    simp only [record, add_sub_cancel, Prod.mk.injEq,funext_iff] at eq
    exact eq
  have level : z.level = z'.level := by
    funext ⟨x,i⟩
    by_cases hx : x ∈ cube o m
    · exact congrArg₂ mixed ((near x hx).1 i) ((near x hx).2.1 i)
    · exact (s.1 _ hx).trans (s'.1 _ hx).symm
  have labels : z.d = z'.d := by
    funext ⟨x,t⟩
    by_cases hx : x ∈ cube o m
    · exact (near x hx).2.2 t
    · exact (s.2 _ hx).trans (s'.2 _ hx).symm
  have p := h.painted σ D
  unfold Retained at r
  rw [level,labels] at p r
  have first : z.x = z'.x := recover p (h'.painted σ D)
    (fun ⟨x,i⟩ hx => (near x hx).1 i) r r'
  have second : z.y = z'.y := by
    funext i
    have eq : mixed (z.x i) (z.y i) = mixed (z'.x i) (z'.y i) := congrFun level i
    rw [first] at eq
    exact (show ∀ a b c, mixed a b = mixed a c → b = c by decide) _ _ _ eq
  exact congr (congrArg₂ Pair.mk first second) labels

end DiamondDimerizationEntropy.PairGraph
