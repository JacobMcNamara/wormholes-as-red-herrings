module

public import Wormholes.BUBordismUniversal
public import Wormholes.BUFiniteCompletion
public import Wormholes.BURigidGeneration

/-!
# The rigid finite part of the reconstructed baby universe category

The sector resolution supplies the dualizable generators. Choosing
the sum universe to include the sizes of the boundary and bordism
types gives a W*-Cauchy completion at that same universe. Both the
linear and symmetric monoidal universal properties apply to the
finite subcategory with no normality requirement on its functors.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Spatial Spatial.Germ.Outward TracePairingData TauCeti
open scoped CBU WStar.FullSubcategory
universe s w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}

namespace UnitaryBordism.Cylinders

variable {unitaryBordisms : UnitaryBordism boundaryFunctor hermitianData} (cylinders :
  unitaryBordisms.Cylinders) [TopologicalSpace unitaryBordisms.Closed]
  (ht : cylinders.Thermal) (partitionFunction : PartitionFunction unitaryBordisms.bordisms.reflection)

local notation "bordismIdentities" => cylinders.diagrams ht
local notation "cylinderGeometry" => cylinders.geometry ht

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000

/-- Finite objects are cut out by the trace of the identity. -/
abbrev finiteObjects : ObjectProperty (cylinders.BabyUniverse.{s} ht partitionFunction) :=
  CBU.finiteObjects (cylinders.toCylinders.collars ht)

theorem finite_iff_dualizable (X : cylinders.BabyUniverse.{s} ht partitionFunction) :
    letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    cylinders.finiteObjects ht partitionFunction X ↔
      Nonempty (ExactPairing X (CBU.barObject (bordismIdentities).laws (cylinderGeometry).unitorLaws X)) ∧
      Nonempty (ExactPairing (CBU.barObject (bordismIdentities).laws (cylinderGeometry).unitorLaws X) X) :=
  (CBU.dualizable_iff (bordismIdentities).laws cylinderGeometry X).symm

/-- The unit is simple and the sector summands have geometric duals. -/
theorem rigid_generation (X : cylinders.BabyUniverse.{s} ht partitionFunction) :
    letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    CBU.IsSector (𝟙_ (cylinders.BabyUniverse.{s} ht partitionFunction)) ∧
    ∃ d : CBU.SectorResolution X, ∀ k : d.occurrences,
      let μ := CBU.ofProjector.{s} k.val.obj
      CBU.IsSector μ ∧
        Nonempty (ExactPairing μ (CBU.barObject (bordismIdentities).laws (cylinderGeometry).unitorLaws μ)) ∧
        Nonempty (ExactPairing (CBU.barObject (bordismIdentities).laws (cylinderGeometry).unitorLaws μ) μ) :=
  CBU.rigid_generation (bordismIdentities).laws cylinderGeometry X

theorem finite_completion :
    WStar.IsCauchyComplete.{max (w+1) u v i s} (cylinders.BabyUniverse.{max (w+1) u v i s} ht
      partitionFunction) ∧
    WStar.Generates.{max (w+1) u v i s} (cylinders.finiteObjects.{max (w+1) u v i s} ht partitionFunction).ι :=
  CBU.finite_completion.{s} (partitionFunction := partitionFunction) (traceFolds :=
    (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds)
    (cylinders.toCylinders.collars ht)

variable {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E]
  [DaggerCategory E] [DaggerPreadditive E] [DaggerLinear ℂ E]
  [∀ X Y : E, Norm (X ⟶ Y)] [CStarCategory E]
  (targetStructure : WStar.Presentation E)
  (F : (cylinders.finiteObjects.{s} ht partitionFunction).FullSubcategory ⥤ E)
  [F.Additive] [F.Linear ℂ] [F.PreservesDagger]

theorem finite_universal (c : WStar.IsCauchyComplete.{max (w+1) u v i s} E) :
    ∃ B : WStar.Extension CBU.presentation targetStructure (cylinders.finiteObjects.{s} ht partitionFunction).ι
      F,
      ∀ N : WStar.Extension CBU.presentation targetStructure (cylinders.finiteObjects.{s} ht
        partitionFunction).ι F,
      ∃! e : B.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧
        ∀ X, B.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X :=
  CBU.finite_universal targetStructure F c

variable [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]

theorem finite_universal_symmetric (c : WStar.IsCauchyComplete.{max (w+1) u v i s} E)
    (t : targetStructure.TensorAction) :
    letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    letI : SymmetricCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.symmetric (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    letI : (cylinders.finiteObjects.{s} ht partitionFunction).IsMonoidal := CBU.finiteObjects_monoidal
      (bordismIdentities).laws cylinderGeometry
    ∀ [F.Braided], IsUnitary (ε F) → (∀ X Y, IsUnitary (μ F X Y)) →
      ∃ B : WStar.FullSubcategory.BraidedExtension CBU.presentation targetStructure
        (cylinders.finiteObjects.{s} ht partitionFunction) F,
        ∀ N : WStar.FullSubcategory.BraidedExtension CBU.presentation targetStructure
          (cylinders.finiteObjects.{s} ht partitionFunction) F,
        ∃! e : B.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
          ∀ X, B.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X :=
  CBU.finite_universal_symmetric (bordismIdentities).laws cylinderGeometry targetStructure F c t

end UnitaryBordism.Cylinders
end Wormholes
