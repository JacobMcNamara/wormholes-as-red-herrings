module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Snake identities of exact pairings

Including the two unitors in each triangle identity gives an endomorphism
of the source or the dual. The right dual constructions below take the
chosen duals explicitly, so they need no global instances.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- The snake endomorphism of the source is the identity. -/
theorem snakeOfExactPairingSource (p : ExactPairing Y X) :
    (ρ_ X).inv ≫ X ◁ p.coevaluation' ≫ (α_ X Y X).inv ≫ p.evaluation' ▷ X ≫
      (λ_ X).hom = 𝟙 X := by
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun f => (ρ_ X).inv ≫ f ≫ (λ_ X).hom) p.coevaluation_evaluation'

/-- The snake endomorphism of the dual is the identity. -/
theorem snakeOfExactPairingDual (p : ExactPairing Y X) :
    (λ_ Y).inv ≫ p.coevaluation' ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ p.evaluation' ≫
      (ρ_ Y).hom = 𝟙 Y := by
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun f => (λ_ Y).inv ≫ f ≫ (ρ_ Y).hom) p.evaluation_coevaluation'

/-- The right dual of a tensor uses the two chosen right duals in reverse order. -/
@[instance_reducible] def rightDualTensor (p : HasRightDual X) (q : HasRightDual Y) :
    HasRightDual (X ⊗ Y) :=
  @hasRightDualTensor C _ _ X Y p q

/-- Transport a right dual across an isomorphism of the paired object. -/
@[instance_reducible] def rightDualOfIso (e : X ≅ Y) (q : HasRightDual Y) :
    HasRightDual X where
  rightDual := q.rightDual
  exact := @exactPairingCongrLeft C _ _ X Y q.rightDual q.exact e

end Wormholes
