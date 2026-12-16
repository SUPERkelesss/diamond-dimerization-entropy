module

/- Adapted from ice-residual-entropy/lean/IceEntropy/NetworkCount.lean
   (H. Chen's ice project, December 2026). -/

public import DiamondDimerizationEntropy.ClosedIce
public import DiamondDimerizationEntropy.Basic
public import Mathlib.Combinatorics.Hall.Finite

/-! Bridge between the port partition function and the perfect matching count. -/

@[expose] public section
namespace DiamondDimerizationEntropy.ClosedIce
open Finset ColorVertex FourierVertex
noncomputable section

variable {N : Type*} (e : Routing N)

/-- The first end is at U, indexed by true. Bonds are indexed at V. -/
def network : Network (Bool × N) (N × Fin 4) where
  ends b := ((true, (e b).1), (false, b.1))
  no_loop b := by simp

variable [Fintype N] [DecidableEq N]

def Chosen (o : N × Fin 4 → Bool) : Prop :=
  (∀ v, (univ.filter fun i => o (v,i)).card = 1) ∧
  (∀ u, (univ.filter fun i => o (e.symm (u,i))).card = 1)

theorem perfect_iff (o : N × Fin 4 → Bool) : (network e).Perfect o ↔ Chosen e o := by
  let n := fun v => (univ.filter fun b => o b = true ∧
    (((network e).ends b).1 = v ∨ ((network e).ends b).2 = v)).card
  have U (u : N) : n (true,u) = (univ.filter fun i => o (e.symm (u,i))).card := by
    unfold n
    rw [card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, card_filter]
    rw [sum_comm]
    simp [network,ite_and,and_comm]
  have V (v : N) : n (false,v) = (univ.filter fun i => o (v,i)).card := by
    unfold n
    rw [card_filter, Fintype.sum_prod_type, card_filter]
    rw [sum_comm]
    simp [network,ite_and,and_comm]
  change (∀ v, n v = 1) ↔ _
  simp only [Chosen,Prod.forall,Bool.forall_bool,U,V]

/-- Hall's condition follows by counting all four ports of every vertex. -/
theorem exists_chosen : ∃ o, Chosen e o := by
  let t (v : N) := univ.image (fun i : Fin 4 => (e (v,i)).1)
  have hall (s : Finset N) : s.card ≤ (s.biUnion t).card := by
    have sub : (s ×ˢ (univ : Finset (Fin 4))).image e ⊆ s.biUnion t ×ˢ univ := by
      intro p hp
      obtain ⟨⟨v,i⟩,h,rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨v,(mem_product.mp h).1,
        mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩,mem_univ _⟩
    have l := card_le_card sub
    rw [card_image_of_injective _ e.injective,card_product,card_product,card_univ,
      Fintype.card_fin] at l
    omega
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have pick (v : N) : ∃ i : Fin 4, (e (v,i)).1 = f v := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (hf v)
    exact ⟨i,hi⟩
  choose k hk using pick
  let o := fun b : N × Fin 4 => decide (b.2 = k b.1)
  refine ⟨o,fun v => by simp [o,card_filter],fun u => ?_⟩
  obtain ⟨v,rfl⟩ := (Finite.surjective_of_injective inj) u
  have eq : (univ.filter fun i => o (e.symm (f v,i))) = {(e (v,k v)).2} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton,o,decide_eq_true_eq]
    constructor
    · intro hi
      let p := e.symm (f v,i)
      have ep : e (p.1,k p.1) = (f v,i) := by
        rw [← hi]
        exact e.apply_symm_apply _
      have ev := inj ((hk p.1).symm.trans (congrArg Prod.fst ep))
      rw [← ev]
      exact (congrArg Prod.snd ep).symm
    · intro hi
      rw [hi,← hk v,Prod.mk.eta,Equiv.symm_apply_apply]
  rw [eq,card_singleton]

theorem count_pos : 0 < (network e).count := by
  classical
  obtain ⟨x,hx⟩ := exists_chosen e
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(perfect_iff _ _).mpr hx⟩⟩

theorem partition_ice_eq_count :
    partition e ice = ((network e).count : ℝ) := by
  classical
  unfold partition Network.count
  rw [← sum_boole, ← Equiv.sum_comp (Equiv.curry N (Fin 4) Bool)]
  refine sum_congr rfl fun o _ => ?_
  rw [perfect_iff,Chosen]
  have hw (x : N → Ports) : weight ice x =
      if ∀ v, (univ.filter fun i => x v i).card = 1 then 1 else 0 := by
    simp only [weight, ice, Fintype.prod_ite_zero, prod_const_one]
  rw [hw, hw]
  simp only [Equiv.curry_apply, send_apply]
  split_ifs <;> simp_all
  · rename_i hv _ hn
    obtain ⟨v, hv'⟩ := hn
    exact hv' (hv v)
  · rename_i hn h
    obtain ⟨v, hv'⟩ := hn
    exact hv' (h.1 v)

end
end DiamondDimerizationEntropy.ClosedIce
