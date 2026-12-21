module

public import Wormholes.BUMonoidal
public import Wormholes.BUTensorWeakSum
public import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Complex linearity of disjoint union

The tensor products on hom spaces supply the preadditive and linear
structures for the two Mathlib whiskering functors.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  (C : boundaryOps.FaithfulCarrier) (unitorLaws : boundaryOps.UnitorLaws)

theorem monoidalPreadditive :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  { whiskerLeft_zero := fun {X Y V} =>
      tensorMap_zero_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        (Y := Y) (Y' := V) (𝟙 X)
    zero_whiskerRight := fun {X Y V} =>
      tensorMap_zero_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        (X := Y) (X' := V) (𝟙 X)
    whiskerLeft_add := fun {X _ _} f g =>
      tensorMap_add_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        (𝟙 X) f g
    add_whiskerRight := fun {X _ _} f g =>
      tensorMap_add_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        f g (𝟙 X) }

theorem monoidalLinear :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidalPreadditive symmetricLaws C unitorLaws
    MonoidalLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidalPreadditive symmetricLaws C unitorLaws
  { whiskerLeft_smul := fun X {_ _} c f =>
      tensorMap_smul_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        c (𝟙 X) f
    smul_whiskerRight := fun c {_ _} f X =>
      tensorMap_smul_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
        c f (𝟙 X) }

end Wormholes.TracePairingData.CBU
