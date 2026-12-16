module

/- Adapted from ice-residual-entropy/lean/IceEntropy/NetworkCopies.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.NetworkCount

/-! Disjoint copies and changes of names preserve the port contraction
for every local weight. Specialize to the indicator of the matching rule. -/

@[expose] public section
namespace DiamondDimerizationEntropy.NetworkCopies
open ClosedIce ColorVertex FourierVertex Finset
noncomputable section

variable {M N : Type*}

def copies (J : Type*) (e : Routing N) : Routing (J × N) :=
  (Equiv.prodAssoc J N (Fin 4)).trans
    (((Equiv.refl J).prodCongr e).trans (Equiv.prodAssoc J N (Fin 4)).symm)

theorem copies_apply (J : Type*) (e : Routing N) (j : J) (n : N) (k : Fin 4) :
    copies J e ((j,n),k) = ((j,(e (n,k)).1),(e (n,k)).2) := rfl

theorem copies_symm_apply (J : Type*) (e : Routing N) (j : J) (n : N) (k : Fin 4) :
    (copies J e).symm ((j,n),k) = ((j,(e.symm (n,k)).1),(e.symm (n,k)).2) := rfl

def rename (f : M ≃ N) (e : Routing N) : Routing M :=
  let g := f.prodCongr (Equiv.refl (Fin 4))
  g.trans (e.trans g.symm)

theorem rename_apply (f : M ≃ N) (e : Routing N) (m : M) (k : Fin 4) :
    rename f e (m,k) = (f.symm (e (f m,k)).1,(e (f m,k)).2) := rfl

theorem rename_symm_apply (f : M ≃ N) (e : Routing N) (m : M) (k : Fin 4) :
    (rename f e).symm (m,k) = (f.symm (e.symm (f m,k)).1,(e.symm (f m,k)).2) := rfl

variable [Fintype N] [DecidableEq N]

theorem partition_copies (J : Type*) [Fintype J] [DecidableEq J]
    (e : Routing N) (F : Ports → ℝ) :
    partition (copies J e) F = partition e F ^ Fintype.card J := by
  have hp := Fintype.prod_sum (fun (_ : J) (x : N → Ports) => weight F x * weight F (send e x))
  rw [Finset.prod_const,Finset.card_univ] at hp
  unfold partition
  rw [hp,← Equiv.sum_comp (Equiv.curry J N Ports)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold weight
  rw [Fintype.prod_prod_type,Fintype.prod_prod_type]
  rfl

theorem count_copies (J : Type*) [Fintype J] [DecidableEq J] (e : Routing N) :
    (network (copies J e)).count = (network e).count ^ Fintype.card J := by
  have hp := partition_copies J e ice
  rw [partition_ice_eq_count,partition_ice_eq_count] at hp
  exact_mod_cast hp

variable [Fintype M] [DecidableEq M]

theorem partition_rename (f : M ≃ N) (e : Routing N) (F : Ports → ℝ) :
    partition (rename f e) F = partition e F := by
  let g := f.symm.arrowCongr (Equiv.refl Ports)
  have hw (x : N → Ports) : weight F (g x) = weight F x :=
    f.prod_comp (fun n => F (x n))
  have hs (x : N → Ports) : send (rename f e) (g x) = g (send e x) := by
    funext m k
    change x (f (f.symm (e.symm (f m,k)).1)) (e.symm (f m,k)).2 =
      x (e.symm (f m,k)).1 (e.symm (f m,k)).2
    rw [f.apply_symm_apply]
  unfold partition
  rw [← Equiv.sum_comp g]
  exact Finset.sum_congr rfl fun x _ => by rw [hs,hw,hw]

theorem count_rename (f : M ≃ N) (e : Routing N) :
    (network (rename f e)).count = (network e).count := by
  have hp := partition_rename f e ice
  rw [partition_ice_eq_count,partition_ice_eq_count] at hp
  exact_mod_cast hp

end
end DiamondDimerizationEntropy.NetworkCopies
