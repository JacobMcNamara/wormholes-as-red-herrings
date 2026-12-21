module

public import Wormholes.BUMateSymmetric

/-!
# Tensor and unit maps of the square of ordered conjugation

The two changes of tensor order cancel by symmetry. Unitarity of the
comparison then expresses the remaining map by the right mate.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal

namespace Wormholes.MonoidalDaggerLaws

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [SymmetricCategory K]

private theorem double_tensor (B : K ⥤ K) [B.LaxBraided] (X Y : K)
    (r : B.obj Y ⊗ B.obj X ⟶ B.obj (X ⊗ Y))
    (s : B.obj (B.obj X) ⊗ B.obj (B.obj Y) ⟶ B.obj (B.obj Y ⊗ B.obj X))
    (hr : μ B X Y = (β_ _ _).hom ≫ r)
    (hs : μ B (B.obj Y) (B.obj X) = (β_ _ _).hom ≫ s) :
    μ (B ⋙ B) X Y = s ≫ B.map r := by
  change μ B (B.obj X) (B.obj Y) ≫ B.map (μ B X Y) = _
  rw [hr, Functor.map_comp, Functor.LaxBraided.braided_assoc, hs, Category.assoc,
    SymmetricCategory.braiding_swap_eq_inv_braiding (B.obj (B.obj X)) (B.obj (B.obj Y)),
    Iso.hom_inv_id_assoc]

variable [RightRigidCategory K] {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)}
  (L : MonoidalDaggerLaws d)

local notation "Bᵈ" => L.reversed ⋙ unmopFunctor K

omit [SymmetricCategory K] in
private theorem map_inverse {X Y : K} (e : X ≅ Y) (h : e.inv = d e.hom) :
    (Bᵈ).map e.inv = rightAdjointMate e.hom := by
  change rightAdjointMate (d e.inv) = _
  rw [h, L.invol]

theorem orderedSquare_tensor (X Y : K)
    (hs : ∀ A B : K, d (β_ A B).hom = (β_ B A).hom)
    (hu : (rightDualTensorIso X Y).inv = d (rightDualTensorIso X Y).hom) :
    letI := L.reversedMonoidal
    μ ((Bᵈ) ⋙ (Bᵈ)) X Y = (rightDualTensorIso (Yᘁ) (Xᘁ)).inv ≫
      rightAdjointMate (rightDualTensorIso X Y).hom := by
  let _ := L.reversedBraided hs
  exact (double_tensor (Bᵈ) X Y (rightDualTensorIso X Y).inv
    (rightDualTensorIso (Yᘁ) (Xᘁ)).inv rfl rfl).trans
    (congrArg (fun f => (rightDualTensorIso (Yᘁ) (Xᘁ)).inv ≫ f)
      (L.map_inverse (rightDualTensorIso X Y) hu))

attribute [local instance high] RightRigidCategory.rightDual

theorem orderedSquare_unit
    (hu : (chosenUnit K).inv = d (chosenUnit K).hom) :
    letI := L.reversedMonoidal
    ε ((Bᵈ) ⋙ (Bᵈ)) = (chosenUnit K).inv ≫ rightAdjointMate (chosenUnit K).hom := by
  let _ := L.reversedMonoidal
  change (𝟙 _ ≫ (chosenUnit K).inv) ≫ (Bᵈ).map (𝟙 _ ≫ (chosenUnit K).inv) = _
  rw [Category.id_comp]
  exact congrArg (fun f => (chosenUnit K).inv ≫ f) (L.map_inverse (chosenUnit K) hu)

end Wormholes.MonoidalDaggerLaws
