module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Restricting pairings to a full monoidal subcategory

The inclusion reflects both triangle identities. If a designated dual object
belongs to the subcategory and pairs in both orders with each object, it
serves as both the left and the right dual there.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (P : ObjectProperty C) [P.IsMonoidal]

/-- Lift an ambient pairing without changing the evaluation or coevaluation. -/
@[instance_reducible] def fullSubcategoryPairing {X Y : P.FullSubcategory}
    (p : ExactPairing X.obj Y.obj) : ExactPairing X Y where
  coevaluation' := ObjectProperty.homMk p.coevaluation'
  evaluation' := ObjectProperty.homMk p.evaluation'
  coevaluation_evaluation' := P.ι.map_injective p.coevaluation_evaluation'
  evaluation_coevaluation' := P.ι.map_injective p.evaluation_coevaluation'

/-- Choose ambient pairings in both orders, keeping the specified dual object. -/
@[instance_reducible] def fullSubcategoryRigid (bar : C → C)
    (hb : ∀ X, P X → P (bar X))
    (hp : ∀ X, P X → Nonempty (ExactPairing X (bar X)) ∧ Nonempty (ExactPairing (bar X) X)) :
    RigidCategory P.FullSubcategory where
  rightDual X :=
    { rightDual := ⟨bar X.obj, hb X.obj X.property⟩
      exact := fullSubcategoryPairing P (Classical.choice (hp X.obj X.property).1) }
  leftDual X :=
    { leftDual := ⟨bar X.obj, hb X.obj X.property⟩
      exact := fullSubcategoryPairing P (Classical.choice (hp X.obj X.property).2) }

end Wormholes
