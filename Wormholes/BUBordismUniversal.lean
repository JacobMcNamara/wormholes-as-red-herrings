module

public import Wormholes.BUQFTUniversal
public import Wormholes.CategoricalReconstruction
public import Wormholes.BUCylinderStrongLimit
public import Wormholes.BUQFTBoundary
public import Wormholes.BUCompletion

/-!
# Appendix C for the given unitary bordism category

The canonical QFT sends a spatial manifold to the corresponding
object of 𝒞_BU, and a bordism to its image under (7.24) followed
by the inclusion into the W*-Cauchy completion. First establish
non-degeneracy (C.2) for this QFT, then prove the universal
property for all targets with the displayed structures.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward TracePairingData TauCeti
open scoped CBU CBUvN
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

/-- The canonical unitary symmetric monoidal structure on Bord_d^𝓧 → 𝒞_BU. -/
abbrev canonicalQFT :
    letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    letI : SymmetricCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.symmetric (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    (CBU.canonicalFunctor.{s} partitionFunction (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds).UnitarySymmetricMonoidal
      (cylinders.ops ht) partitionFunction :=
  CBU.canonicalMonoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws

theorem categoryLaws :
    letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    WStar.IsCauchyComplete.{s} (cylinders.BabyUniverse.{s} ht partitionFunction) ∧
      (CBU.presentation.{s} (partitionFunction := partitionFunction)
        (traceFolds := (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds)).TensorAction :=
  ⟨CBU.isCauchyComplete, CBU.tensorAction (bordismIdentities).laws (cylinderGeometry).carrier
    (cylinderGeometry).unitorLaws⟩

theorem canonicalQFT_nondegenerate :
    (CBU.canonicalFunctor.{s} partitionFunction (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds).Nondegenerate
      CBU.presentation (cylinders.toCylinders.collars ht) :=
  CBU.canonicalFunctor_nondegenerate partitionFunction
    (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds
    (cylinders.toCylinders.collars ht)

variable {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E]
  [DaggerCategory E] [DaggerPreadditive E] [DaggerLinear ℂ E]
  [∀ X Y : E, Norm (X ⟶ Y)] [CStarCategory E]
  [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E]
  {𝒵 : unitaryBordisms.bordisms.tracePairingData.BordismDaggerFunctor E} {targetStructure : WStar.Presentation E}

/-- Appendix C for the baby universe category constructed from the bordism input. -/
theorem universal (L : 𝒵.UnitarySymmetricMonoidal (cylinders.ops ht) partitionFunction)
    (t : targetStructure.TensorNormal)
    (n : 𝒵.Nondegenerate targetStructure (cylinders.toCylinders.collars ht)) (c : WStar.IsCauchyComplete.{s} E) :
    letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    letI : SymmetricCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
      CBU.symmetric (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    ∃ A : BordismDaggerFunctor.SymmetricMonoidalExtension (cylinders.canonicalQFT.{s} ht partitionFunction)
      L targetStructure,
      A.functor.Faithful ∧
      ∀ B : BordismDaggerFunctor.SymmetricMonoidalExtension (cylinders.canonicalQFT.{s} ht partitionFunction)
        L targetStructure,
        ∃! e : A.functor ≅ B.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
          ∀ X, (A.restriction X).hom ≫ e.hom.app (CBU.embedding.{s}.obj ⟨X⟩) =
            (B.restriction X).hom :=
  L.universal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
    (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds t n c

end UnitaryBordism.Cylinders
end Wormholes
