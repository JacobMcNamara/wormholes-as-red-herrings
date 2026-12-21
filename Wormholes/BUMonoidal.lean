module

public import Wormholes.BUTensorCoherence
public import Wormholes.BUTensorBraiding
public import Wormholes.BUTensorNormal
public import Wormholes.TensorPresentation

/-!
# The symmetric monoidal structure of 𝒞_BU

Disjoint union and its structural isomorphisms extend to arbitrary
Hilbert sums and images of projections. The Lean instance is local
to the chosen geometric data.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  (C : boundaryOps.FaithfulCarrier) (unitorLaws : boundaryOps.UnitorLaws)

/-- The simultaneous disjoint union with its proved coherence diagrams. -/
def tensorPresentation : TensorPresentation (CBU.{w} bordisms partitionFunction traceFolds) where
  obj := tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  map := @tensorMap _ _ _ _ _ reflection bordisms partitionFunction traceFolds disjointUnion
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  one := tensorUnit spatial partitionFunction traceFolds
  assoc := tensorAssoc symmetricLaws
  left := insertL symmetricLaws unitorLaws
  right := insertR symmetricLaws unitorLaws
  swap := tensorSwap symmetricLaws
  id := tensorMap_id symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  comp f g h k := tensorMap_comp symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue f g h k
  assoc_nat f g h := tensorAssoc_natural symmetricLaws f g h
  left_nat f := removeL_natural symmetricLaws unitorLaws f
  right_nat f := removeR_natural symmetricLaws unitorLaws f
  swap_nat f g := tensorSwap_natural symmetricLaws f g
  pentagon := tensorPentagon symmetricLaws C
  triangle := tensorTriangle_inv symmetricLaws C unitorLaws
  forward := tensorHexagon_forward symmetricLaws C
  reverse := tensorHexagon_reverse symmetricLaws C
  symmetry := tensorSymmetry symmetricLaws C

/-- The disjoint union as a Mathlib monoidal category structure. -/
@[instance_reducible] def monoidal : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
  (tensorPresentation symmetricLaws C unitorLaws).monoidal

/-- Exchange of components gives the symmetry on all projection images. -/
@[instance_reducible] def symmetric :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
  (tensorPresentation symmetricLaws C unitorLaws).symmetric

end Wormholes.TracePairingData.CBU
