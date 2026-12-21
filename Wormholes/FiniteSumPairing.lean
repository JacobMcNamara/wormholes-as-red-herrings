module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings on finite sums

For two objects presented by finite families of inclusions and projections,
sum the component pairings. In each triangle identity, one family's
orthogonality removes the mixed terms and the other family's resolution of
the identity reassembles the diagonal. No braiding is used.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

section
variable {A B D E : C} (η : 𝟙_ C ⟶ A ⊗ B) (ε : E ⊗ D ⟶ 𝟙_ C)
  (a : A ⟶ X) (b : B ⟶ Y) (d : X ⟶ D) (e : Y ⟶ E)

private theorem sumPairing_rightTerm :
    Y ◁ (η ≫ (a ⊗ₘ b)) ≫ (α_ Y X Y).inv ≫ ((e ⊗ₘ d) ≫ ε) ▷ Y =
      e ▷ 𝟙_ C ≫ E ◁ η ≫ (α_ E A B).inv ≫ (E ◁ (a ≫ d)) ▷ B ≫ ε ▷ B ≫ 𝟙_ C ◁ b := by
  rw [whiskerLeft_comp_assoc, comp_whiskerRight, ← id_tensorHom Y (a ⊗ₘ b),
    associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
    tensorHom_comp_tensorHom, Category.id_comp, ← whisker_exchange_assoc e η,
    ← whisker_exchange ε b, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, ← tensorHom_def, ← tensorHom_def_assoc]

private theorem sumPairing_leftTerm :
    (η ≫ (a ⊗ₘ b)) ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ((e ⊗ₘ d) ≫ ε) =
      𝟙_ C ◁ d ≫ η ▷ D ≫ (α_ A B D).hom ≫ A ◁ ((b ≫ e) ▷ D) ≫ A ◁ ε ≫ a ▷ 𝟙_ C := by
  rw [comp_whiskerRight_assoc, whiskerLeft_comp, ← tensorHom_id (a ⊗ₘ b) X,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc,
    tensorHom_comp_tensorHom, Category.id_comp, whisker_exchange_assoc η d,
    whisker_exchange a ε, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← tensorHom_def', ← tensorHom_def'_assoc]

end

variable [Preadditive C] [MonoidalPreadditive C] {ι : Type w} [Fintype ι]
  {A B : ι → C} (h : ∀ i, ExactPairing (A i) (B i))
  (a : ∀ i, A i ⟶ X) (a' : ∀ i, X ⟶ A i) (b : ∀ i, B i ⟶ Y) (b' : ∀ i, Y ⟶ B i)
  (ha : ∀ i, a i ≫ a' i = 𝟙 (A i)) (ha' : ∀ i j, i ≠ j → a i ≫ a' j = 0)
  (hA : ∑ i, (a' i ≫ a i) = 𝟙 X)
  (hb : ∀ i, b i ≫ b' i = 𝟙 (B i)) (hb' : ∀ i j, i ≠ j → b i ≫ b' j = 0)
  (hB : ∑ i, (b' i ≫ b i) = 𝟙 Y)

/-- Assemble exact pairings on the summands into an exact pairing on the two sums. -/
@[instance_reducible] def finiteSumPairing : ExactPairing X Y where
  coevaluation' := ∑ i, (@ExactPairing.coevaluation C _ _ (A i) (B i) (h i) ≫ (a i ⊗ₘ b i))
  evaluation' := ∑ i, ((b' i ⊗ₘ a' i) ≫ @ExactPairing.evaluation C _ _ (A i) (B i) (h i))
  coevaluation_evaluation' := by
    rw [whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp]
    simp only [Preadditive.comp_sum]
    calc
      _ = ∑ i, ((ρ_ Y).hom ≫ (b' i ≫ b i) ≫ (λ_ Y).inv) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · let := h i
          rw [sumPairing_rightTerm, ha, whiskerLeft_id, id_whiskerRight, Category.id_comp,
            ExactPairing.coevaluation_evaluation_assoc (A i) (B i),
            rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, Category.assoc]
        · intro j _ hji
          rw [sumPairing_rightTerm, ha' i j hji.symm]
          simp
      _ = _ := by rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hB, Category.id_comp]
  evaluation_coevaluation' := by
    rw [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp]
    simp only [Preadditive.comp_sum]
    calc
      _ = ∑ i, ((λ_ X).hom ≫ (a' i ≫ a i) ≫ (ρ_ X).inv) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · let := h i
          rw [sumPairing_leftTerm, hb, id_whiskerRight, whiskerLeft_id, Category.id_comp,
            ExactPairing.evaluation_coevaluation_assoc (A i) (B i),
            leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality, Category.assoc]
        · intro j _ hji
          rw [sumPairing_leftTerm, hb' i j hji.symm]
          simp
      _ = _ := by rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hA, Category.id_comp]

theorem finiteSumPairing_coevaluation :
    @ExactPairing.coevaluation C _ _ X Y (finiteSumPairing h a a' b b' ha ha' hA hb hb' hB) =
      ∑ i, (@ExactPairing.coevaluation C _ _ (A i) (B i) (h i) ≫ (a i ⊗ₘ b i)) := rfl

theorem finiteSumPairing_evaluation :
    @ExactPairing.evaluation C _ _ X Y (finiteSumPairing h a a' b b' ha ha' hA hb hb' hB) =
      ∑ i, ((b' i ⊗ₘ a' i) ≫ @ExactPairing.evaluation C _ _ (A i) (B i) (h i)) := rfl

end Wormholes
