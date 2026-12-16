module

public import DiamondDimerizationEntropy.TranslationGraph

/-!
On the product G × H the diagonal wiring translates both coordinates.
Changing y to y - f x makes the second coordinate constant away from
the defects of f. The resulting network consists of |H| copies of G
except at a controlled number of rewired edges.
-/

@[expose] public section
namespace DiamondDimerizationEntropy.Translation
open Grid3 PhysicalBoxes ClosedIce Rewire NetworkCopies OpenRouting Finset
noncomputable section

variable {G H T : Type} [AddCommGroup G] [AddCommGroup H]
  (P : Pattern T) (φ : Cell →+ G) (ψ : Cell →+ H) (f : G → H)

def shear (T : Type) (f : G → H) : ((G × H) × T) ≃ H × G × T where
  toFun p := (p.1.2 - f p.1.1,p.1.1,p.2)
  invFun p := ((p.2.1,p.1 + f p.2.1),p.2.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

def splitWire (P : Pattern T) (φ : Cell →+ G) (f : G → H) :=
  rename (shear T f) (copies H (wire P φ))

theorem split_orbits : Orbits (splitWire P φ f) key :=
  ((transitive P φ).copies H).rename (shear T f)

theorem unchanged_key (p : Slot ((G × H) × T)) :
    key ((wire P (φ.prod ψ)).symm (splitWire P φ f p)) = key p := by
  rcases p with ⟨⟨⟨x,y⟩,d⟩,k⟩
  simp [key,splitWire,rename_apply,copies_apply,shear,wire]

/-- S contains precisely the bonds on which a local coordinate relation
is allowed to fail. -/
def Compatible (S : Finset (Slot (G × T))) : Prop :=
  ∀ (x : G) (d : T) (k : Fin 4), ((x,d),k) ∉ S →
    f (x + φ (delta P d k)) = f x + ψ (delta P d k)

def copySlot (p : Slot (G × T) × H) : Slot ((G × H) × T) :=
  (((p.1.1.1,p.2),p.1.1.2),p.1.2)

variable [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

theorem compare_product (S : Finset (Slot (G × T))) (fit : Compatible P φ ψ f S) :
    |Real.log (network (wire P (φ.prod ψ))).count -
      (Fintype.card H : ℝ) * Real.log (network (wire P φ)).count| ≤
    (S.card : ℝ) * Fintype.card H * Real.log 2 := by
  let B := (S ×ˢ (univ : Finset H)).image copySlot
  have a : ∀ p ∉ B, wire P (φ.prod ψ) p = splitWire P φ f p := by
    rintro ⟨⟨⟨x,y⟩,d⟩,k⟩ hu
    have e := fit x d k fun h => hu <| mem_image.mpr
      ⟨(((x,d),k),y),mem_product.mpr ⟨h,mem_univ _⟩,rfl⟩
    simp [splitWire,rename_apply,shear,copies_apply,wire_apply,e,Prod.mk_add_mk,← add_assoc]
  have l := log_bound _ _ _ a (transitive P _) (split_orbits P φ f) (unchanged_key P φ ψ f)
  rw [splitWire,count_rename,count_copies,Nat.cast_pow,Real.log_pow] at l
  have c : B.card ≤ S.card * Fintype.card H :=
    card_image_le.trans_eq (by rw [card_product,card_univ])
  exact l.trans <| mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)

variable [Nonempty T]

theorem seam_rate (S : Finset (Slot (G × T))) (fit : Compatible P φ ψ f S) :
    |rate P (φ.prod ψ) - rate P φ| ≤
      (S.card : ℝ) * Real.log 2 / (2 * (Fintype.card T : ℝ) * Fintype.card G) := by
  have gt : (0:ℝ) < Fintype.card T := by positivity
  have gg : (0:ℝ) < Fintype.card G := by positivity
  have gh : (0:ℝ) < Fintype.card H := by positivity
  let a := Real.log (network (wire P (φ.prod ψ))).count
  let b := Real.log (network (wire P φ)).count
  have e : rate P (φ.prod ψ) - rate P φ =
      (a - Fintype.card H * b) /
        (2 * (Fintype.card T : ℝ) * Fintype.card G * Fintype.card H) := by
    rw [rate,rate,Fintype.card_prod,Nat.cast_mul]
    unfold a b
    field_simp
  rw [e,abs_div,abs_of_pos (by positivity :
    0 < 2 * (Fintype.card T : ℝ) * Fintype.card G * Fintype.card H)]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (compare_product P φ ψ f S fit).trans_eq ?_
  field_simp

theorem product_rate :
    |rate P (φ.prod ψ) - rate P φ| ≤
      2 * Real.log 2 * ((bad φ ψ f).card / (Fintype.card G : ℝ)) := by
  let S : Finset (Slot (G × T)) := (bad φ ψ f ×ˢ univ) ×ˢ univ
  have e : Compatible P φ ψ f S := by
    intro x d k h
    simp [S] at h
    exact h _ (near P d k)
  refine (seam_rate P φ ψ f S e).trans_eq ?_
  simp only [S,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  norm_num

omit [Nonempty T] in
theorem product_symmetry : rate P (φ.prod ψ) = rate P (ψ.prod φ) := by
  let e := (Equiv.prodComm G H).prodCongr (Equiv.refl T)
  have r : wire P (φ.prod ψ) = rename e (wire P (ψ.prod φ)) := by
    apply Equiv.ext
    rintro ⟨⟨⟨x,y⟩,d⟩,k⟩
    rfl
  rw [rate,rate,r,count_rename,Fintype.card_prod,Fintype.card_prod,
    Nat.mul_comm (Fintype.card G)]

end
end DiamondDimerizationEntropy.Translation
