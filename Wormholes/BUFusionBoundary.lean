module

public import Wormholes.BUFusionDecomposition
public import Wormholes.BUBarOverlap
public import Wormholes.BUSectorClassification
public import Wormholes.BUTensorEmbedding

/-!
# Sector multiplicities of a disjoint union of boundaries

Transport the product decomposition along the canonical unitary that
identifies the tensor product of the objects prepared by B and C with
the object prepared by B ⊔ C.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

attribute [local irreducible] tensor tensorMap

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 60000

variable (B C : Obj)

theorem prepared_eq_embedding (A : Obj) : prepared.{w} partitionFunction traceFolds A = embedding.{w}.obj d[A] :=
  ofProjector_identity.{w} d[A]

def preparedTensor (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (B C : Obj) :
    {e : prepared.{w} partitionFunction traceFolds B ⊠ prepared partitionFunction traceFolds C ≅ prepared
      partitionFunction traceFolds (disjointUnion.obj B C) //
      e.inv = dagger e.hom} := by
  rw [prepared_eq_embedding, prepared_eq_embedding, prepared_eq_embedding]
  exact ⟨embeddingTensor symmetricLaws ⟨B⟩ ⟨C⟩, embeddingTensor_unitary symmetricLaws _ _⟩

attribute [local irreducible] preparedTensor

def unitaryBlock {X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)
    (e : {e : X ≅ Y // e.inv = dagger e.hom}) (k : sectors.Index) :
    sectorHilbert sectors cylinders k X ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders k Y :=
  blockUnitary sectors cylinders e.val e.property k

theorem unitaryBlock_apply {X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders :
    bordisms.CylinderSemigroup)
    (e : {e : X ≅ Y // e.inv = dagger e.hom}) (k : sectors.Index) (x : sectorHilbert sectors cylinders k X) :
    unitaryBlock sectors cylinders e k x = sectorMap sectors cylinders k e.val.hom x := rfl

/-- Apply the unitary identification with the object prepared by B ⊔ C. -/
def fusionPost (k : sectors.Index) :
    sectorHilbert sectors cylinders k (prepared.{w} partitionFunction traceFolds B ⊠ prepared partitionFunction
      traceFolds C) ≃ₗᵢ[ℂ]
      HomFromSector.{w} sectors cylinders k (disjointUnion.obj B C) :=
  unitaryBlock sectors cylinders (preparedTensor symmetricLaws partitionFunction traceFolds B C) k

attribute [local irreducible] fusionPost

def boundaryFusion (k : sectors.Index) :
    fusionSum symmetricLaws sectors (prepared.{w} partitionFunction traceFolds B)
      (prepared partitionFunction traceFolds C) k ≃ₗᵢ[ℂ]
      HomFromSector.{w} sectors cylinders k (disjointUnion.obj B C) :=
  (fusionDecomposition symmetricLaws sectors (prepared.{w} partitionFunction traceFolds B)
    (prepared partitionFunction traceFolds C) k).trans
    (fusionPost symmetricLaws sectors B C k)

theorem boundaryFusion_pure (k i j : sectors.Index) (x : HomFromSector.{w} sectors cylinders i B)
    (y : HomFromSector.{w} sectors cylinders j C) (z : fusionSpace.{w} symmetricLaws sectors i j k) :
    boundaryFusion symmetricLaws sectors B C k
        (lp.single 2 (i,j) (HilbertObject.triplePure x y z)) =
      fusionPost symmetricLaws sectors B C k (fuse symmetricLaws sectors x y z) := by
  rw [boundaryFusion, LinearIsometryEquiv.trans_apply, fusionDecomposition_pure]

end Wormholes.TracePairingData.CBU
