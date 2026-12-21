module

public import Wormholes.BUBordismUniversal
public import Wormholes.BUPivotalCoherence
public import Wormholes.CategoricalTannaka

/-!
# The baby universe category, its pivotal structures and its universal property

The category 𝒞_BU is W*-Cauchy complete. The canonical functor from
bordisms is non-degenerate and has the universal property of
Proposition C.2. On 𝒞_BU^fd the symmetry and the unitary duality
give the two pivotal structures j_sym and j_† with j_sym = j_† ∘ θ.
All these assertions are proved for the same category.
-/

@[expose] public noncomputable section

namespace Wormholes

open CategoryTheory Spatial Spatial.Germ.Outward TracePairingData TauCeti
open scoped CBU CBUvN
universe s p q w u v i j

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


/-- The universal property quantifies over other complete target
categories. The corresponding universe levels are arbitrary. -/
structure BabyUniverseLaws : Prop where
  category :
      letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
        CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
      WStar.IsCauchyComplete.{s} (cylinders.BabyUniverse.{s} ht partitionFunction) ∧
        (CBU.presentation.{s} (partitionFunction := partitionFunction)
          (traceFolds := (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds)).TensorAction
  nondegenerate :
      (CBU.canonicalFunctor.{s} partitionFunction (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds).Nondegenerate
        CBU.presentation (cylinders.toCylinders.collars ht)
  /-- On 𝒞_BU^fd the pivotal structure induced by symmetry differs from
  the one induced by † by the twist θ. Lean reads `≪≫` from left to right. -/
  pivotalStructures : ∀ X : CBU.CBUfd.{s} (cylinders.toCylinders.collars ht) partitionFunction
      (bordismIdentities).laws.toGluingIdentities.presentation.traceFolds,
    CBU.symmetricPivotal (bordismIdentities).laws (cylinderGeometry) X =
      (CBU.finiteTwistIso (bordismIdentities).laws (cylinderGeometry)).app X ≪≫ CBU.daggerPivotal
        (bordismIdentities).laws (cylinderGeometry) X
  /-- Proposition C.2 for a target V. The assumptions after `L`
  refer to V and to its QFT. The extension is faithful and unique
  up to a unique compatible unitary monoidal natural isomorphism. -/
  universal : ∀ {V : Type p} [Category.{q} V] [Preadditive V] [Linear ℂ V]
      [DaggerCategory V] [DaggerPreadditive V] [DaggerLinear ℂ V]
      [∀ X Y : V, Norm (X ⟶ Y)] [CStarCategory V]
      [MonoidalCategory V] [SymmetricCategory V] [MonoidalPreadditive V] [MonoidalLinear ℂ V]
      {𝒵 : unitaryBordisms.bordisms.tracePairingData.BordismDaggerFunctor V} {targetStructure :
        WStar.Presentation V}
      (L : 𝒵.UnitarySymmetricMonoidal (cylinders.ops ht) partitionFunction), targetStructure.TensorNormal →
        𝒵.Nondegenerate targetStructure (cylinders.toCylinders.collars ht) → WStar.IsCauchyComplete.{s} V →
        letI : MonoidalCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
          CBU.monoidal (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
        letI : SymmetricCategory (cylinders.BabyUniverse.{s} ht partitionFunction) :=
          CBU.symmetric (bordismIdentities).laws (cylinderGeometry).carrier (cylinderGeometry).unitorLaws
        ∃ A : BordismDaggerFunctor.SymmetricMonoidalExtension (cylinders.canonicalQFT.{s} ht partitionFunction)
          L targetStructure,
          A.functor.Faithful ∧
          ∀ B : BordismDaggerFunctor.SymmetricMonoidalExtension (cylinders.canonicalQFT.{s} ht
            partitionFunction) L targetStructure,
            ∃! e : A.functor ≅ B.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
              ∀ X, (A.restriction X).hom ≫ e.hom.app (CBU.embedding.{s}.obj ⟨X⟩) =
                (B.restriction X).hom

theorem babyUniverseLaws : cylinders.BabyUniverseLaws.{s,p,q} ht partitionFunction where
  category := cylinders.categoryLaws ht partitionFunction
  nondegenerate := cylinders.canonicalQFT_nondegenerate ht partitionFunction
  pivotalStructures := CBU.symmetricPivotal_factor (bordismIdentities).laws (cylinderGeometry)
  universal := cylinders.universal ht partitionFunction

end UnitaryBordism.Cylinders
end Wormholes
