module

public import Wormholes.SectorDimension

/-!
# Gluing for the tensor product of morphisms

We use the gluing identity supplied by the symmetric monoidal laws
for disjoint union.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

theorem tensorGlue (symmetricLaws : boundaryOps.SymmetricLaws) :
    symmetricLaws.ketBoundaryIsos.partialComposition.Gluing := symmetricLaws.coherent.gluing

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
