module

public import Wormholes.BUBridge
public import Wormholes.BURegularVectors
public import Wormholes.Modular

/-!
# The two actions on ⟨⟨A | B⟩⟩

Postcomposition on B and precomposition on A by morphisms in 𝒞_BU^vN
commute. On a pair of half-ER bridges the two actions apply to the
two factors separately.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B C E : Obj}

/-- Precomposition by T on ⟨⟨A | B⟩⟩ sends x to (T† ∘ x†)†. -/
def overlapRight (T : identityProjector partitionFunction traceFolds C ⟶ identityProjector partitionFunction
    traceFolds A) :
    bordisms.RightFamily partitionFunction C A :=
  modularL partitionFunction (imageDagger partitionFunction traceFolds T).val

theorem overlapRight_apply (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (B : Obj) (x : bordisms.HSHom partitionFunction A B) :
    overlapRight T B x = bordisms.dagger partitionFunction ((imageDagger partitionFunction traceFolds T).val B
      (bordisms.dagger partitionFunction x)) := rfl

theorem dagger_overlapRight (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (B : Obj) (x : bordisms.HSHom partitionFunction A B) :
    bordisms.dagger partitionFunction (overlapRight T B x) = (imageDagger partitionFunction traceFolds T).val B
      (bordisms.dagger partitionFunction x) :=
  bordisms.dagger_invol partitionFunction ((imageDagger partitionFunction traceFolds T).val B
    (bordisms.dagger partitionFunction x))

theorem overlapRight_regularArrow (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
    (x : bordisms.HSHom partitionFunction C A) (B : Obj) :
    overlapRight (regularArrow partitionFunction traceFolds x) B =
      (compose partitionFunction traceFolds C A B).flip x := by
  rw [overlapRight, ← regularArrow_dagger, regularArrow_val, modularL_regularL,
    bordisms.dagger_invol]
  rfl

theorem overlapRight_id (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (A B : Obj) :
    overlapRight (𝟙 (identityProjector partitionFunction traceFolds A)) B = ContinuousLinearMap.id ℂ _ := by
  ext x
  rw [overlapRight_apply, imageDagger_id]
  exact bordisms.dagger_invol partitionFunction x

theorem overlapRight_comp (T : identityProjector partitionFunction traceFolds E ⟶
    identityProjector partitionFunction traceFolds C)
    (U : identityProjector partitionFunction traceFolds C ⟶ identityProjector partitionFunction traceFolds A)
      (B : Obj) :
    overlapRight (T ≫ U) B = (overlapRight T B).comp (overlapRight U B) := by
  ext x
  rw [ContinuousLinearMap.comp_apply, overlapRight_apply, overlapRight_apply,
    overlapRight_apply, imageDagger_comp, bordisms.dagger_invol]
  rfl

theorem overlapRight_adjoint (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (B : Obj) :
    (overlapRight T B).adjoint = overlapRight (imageDagger partitionFunction traceFolds T) B := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  apply star_injective
  rw [← bordisms.dagger_inner partitionFunction, ← bordisms.dagger_inner partitionFunction,
    dagger_overlapRight, dagger_overlapRight,
    imageDagger_invol]
  exact ((T.val B).adjoint_inner_right (bordisms.dagger partitionFunction x)
    (bordisms.dagger partitionFunction y)).symm

theorem overlapRight_norm (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (B : Obj) : ‖overlapRight T B‖ = ‖T.val B‖ := by
  erw [overlapRight, modularL_norm, imageDagger_apply, ContinuousLinearMap.adjoint.norm_map]

theorem overlapRight_inCommutant (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A) :
    InCommutant partitionFunction traceFolds (overlapRight T) := by
  erw [inCommutant_iff_modularR_rightLinear, overlapRight, modularR_modularL]
  have h := (imageDagger partitionFunction traceFolds T).property.1
  exact ⟨h.1, rightLinear_of_inBicommutant partitionFunction traceFolds h⟩

theorem overlapRight_commute (T : identityProjector partitionFunction traceFolds B ⟶
    identityProjector partitionFunction traceFolds E)
    (U : identityProjector partitionFunction traceFolds C ⟶ identityProjector partitionFunction traceFolds A)
      (x : bordisms.HSHom partitionFunction A B) :
    T.val C (overlapRight U B x) = overlapRight U E (T.val A x) :=
  T.property.1.2 _ (overlapRight_inCommutant U) x

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup) {i : sectors.Index}

/-- An outgoing multiplier acts on the outgoing leg alone. -/
theorem bridge_left (T : identityProjector partitionFunction traceFolds B ⟶
    identityProjector partitionFunction traceFolds C)
    (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A) :
    T.val A (bridge sectors cylinders f g) = bridge sectors cylinders (f ≫ T) g :=
  multiplier_compose partitionFunction traceFolds T.property.1 ((repHSProjector cylinders sectors i).outKet f)
    (bordisms.dagger partitionFunction ((repHSProjector cylinders sectors i).outKet g))

/-- An incoming multiplier acts by its adjoint on the incoming leg. -/
theorem bridge_right (T : identityProjector partitionFunction traceFolds C ⟶
    identityProjector partitionFunction traceFolds A)
    (f : ProjectorHomFromSector sectors i B) (g : ProjectorHomFromSector sectors i A) :
    overlapRight T B (bridge sectors cylinders f g) = bridge sectors cylinders f (g ≫
      imageDagger partitionFunction traceFolds T) := by
  erw [overlapRight_apply, bridge_dagger, bridge_left, bridge_dagger]
  rfl

end Wormholes.TracePairingData.CBU
