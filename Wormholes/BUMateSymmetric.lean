module

public import Wormholes.BUMateConjugation
public import Wormholes.BURightMateSymmetry

/-!
# Symmetry and conjugation

The compatibility with exchange uses the adjoint of the symmetry.
The reversed monoidal structure itself only used the dagger and duals.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite Functor.OplaxMonoidal

namespace Wormholes.MonoidalDaggerLaws

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d)

theorem reversed_map {X Y : K} (f : X ⟶ Y) :
    (L.reversed.map f).unmop = rightAdjointMate (d f) := rfl

theorem reversed_tensor (X Y : K) :
    letI := L.reversedMonoidal
    (δ L.reversed X Y).unmop = (rightDualTensorIso X Y).hom := rfl

theorem reversed_unit :
    letI := L.reversedMonoidal
    (η L.reversed).unmop = (chosenUnit K).hom := rfl

variable [SymmetricCategory K]

@[instance_reducible] def reversedBraided
    (h : ∀ X Y : K, d (β_ X Y).hom = (β_ Y X).hom) : L.reversed.Braided where
  toMonoidal := L.reversedMonoidal
  braided X Y := by
    apply MonoidalOpposite.hom_ext
    change (rightDualTensorIso X Y).inv ≫ rightAdjointMate (d (β_ X Y).hom) =
      (β_ (Yᘁ) (Xᘁ)).hom ≫ (rightDualTensorIso Y X).inv
    rw [h, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact rightDualTensorIso_braiding Y X

end Wormholes.MonoidalDaggerLaws
