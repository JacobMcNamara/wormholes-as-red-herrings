module

public import Wormholes.BUDaggerDualTensor
public import Wormholes.BURightDualAssociativity
public import Wormholes.BURightDualUnit
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The reversed monoidal functor of a dagger and chosen right duals

Compose the dagger with the right mate. The resulting covariant functor
has a strong monoidal structure with values in the monoidal opposite.
The comparison comes from the pairings, without invoking a braiding.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace Wormholes.MonoidalDaggerLaws

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d)

/-- A covariant functor whose map takes the right mate of the adjoint. -/
@[implicit_reducible] def conjugation : K ⥤ K where
  obj X := Xᘁ
  map f := rightAdjointMate (d f)
  map_id X := by rw [L.id, rightAdjointMate_id]
  map_comp f g := by rw [L.comp, comp_rightAdjointMate]

/-- Express reversal of the tensor order in the target. -/
def reversed : K ⥤ Kᴹᵒᵖ := L.conjugation ⋙ mopFunctor K

theorem conjugation_tensor {X X' Y Y' : K} (f : X ⟶ X') (g : Y ⟶ Y') :
    L.conjugation.map (f ⊗ₘ g) ≫ (rightDualTensorIso X' Y').hom =
      (rightDualTensorIso X Y).hom ≫ (L.conjugation.map g ⊗ₘ L.conjugation.map f) := by
  change rightAdjointMate (d (f ⊗ₘ g)) ≫ _ = _
  rw [L.tensor]
  exact rightDualTensorIso_naturality _ _

/-- Use the dual selected by the rigid structure even at the unit. -/
def chosenUnit (K : Type u) [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K] :
    @HasRightDual.rightDual K _ _ _ (RightRigidCategory.rightDual (𝟙_ K)) ≅ 𝟙_ K :=
  @rightDualUnitIso K _ _ (RightRigidCategory.rightDual (𝟙_ K))

/-- The tensor isomorphism points from the reversed product of the duals
to the dual of the product. Its inverse is the usual comparison by mates. -/
def reversedCore : L.reversed.CoreMonoidal := by
  letI : HasRightDual (𝟙_ K) := RightRigidCategory.rightDual (𝟙_ K)
  refine Functor.CoreMonoidal.mk' (F := L.reversed) (chosenUnit K).symm.mop
    (fun X Y => (rightDualTensorIso X Y).symm.mop) ?_ ?_ ?_ ?_ ?_
  · intro X Y f Z
    apply MonoidalOpposite.hom_ext
    have h := L.conjugation_tensor f (𝟙 Z)
    erw [Functor.map_id, tensorHom_id, id_tensorHom] at h
    exact h.symm
  · intro X Y Z f
    apply MonoidalOpposite.hom_ext
    have h := L.conjugation_tensor (𝟙 Z) f
    erw [Functor.map_id, id_tensorHom, tensorHom_id] at h
    exact h.symm
  · intro X Y Z
    apply MonoidalOpposite.hom_ext
    change (rightDualTensorIso (X ⊗ Y) Z).hom ≫ Zᘁ ◁ (rightDualTensorIso X Y).hom ≫
      (α_ (Zᘁ) (Yᘁ) (Xᘁ)).inv = rightAdjointMate (d (α_ X Y Z).hom) ≫
        (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ Xᘁ
    rw [L.assoc, ← Category.assoc, rightDualTensorIso_associativity]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro X
    apply MonoidalOpposite.hom_ext
    change (ρ_ (Xᘁ)).inv = L.conjugation.map (λ_ X).inv ≫
      (rightDualTensorIso (𝟙_ K) X).hom ≫ Xᘁ ◁ (rightDualUnitIso K).hom
    apply (cancel_epi (L.conjugation.map (λ_ X).hom)).mp
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.id_comp]
    change rightAdjointMate (d (λ_ X).hom) ≫ _ = _
    rw [L.left, rightDualTensorIso_leftUnitor]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, id_tensorHom]
  · intro X
    apply MonoidalOpposite.hom_ext
    change (λ_ (Xᘁ)).inv = L.conjugation.map (ρ_ X).inv ≫
      (rightDualTensorIso X (𝟙_ K)).hom ≫ (rightDualUnitIso K).hom ▷ Xᘁ
    apply (cancel_epi (L.conjugation.map (ρ_ X).hom)).mp
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.id_comp]
    change rightAdjointMate (d (ρ_ X).hom) ≫ _ = _
    rw [L.right, rightDualTensorIso_rightUnitor]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, tensorHom_id]

@[instance_reducible] def reversedMonoidal : L.reversed.Monoidal :=
  L.reversedCore.toMonoidal

end Wormholes.MonoidalDaggerLaws
