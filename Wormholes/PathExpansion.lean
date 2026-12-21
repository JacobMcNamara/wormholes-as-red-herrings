module

public import Wormholes.TensoratorComponents
public import Wormholes.CombineColumns

/-!
# Expanding the two parenthesizations through one intermediate channel
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

variable (tensorators : symmetricLaws.TensoratorMatrices sectors)

theorem pathL_expand (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathL sectors tensorators i j k a b c m z =
      ∑ p : symmetricLaws.FusionBasisIndex sectors i j, ∑ r : FiberIndex cylinders sectors
        (symmetricLaws.outputSector sectors i j p),
        (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators •
          (symmetricLaws.tensoratorComponent sectors tensorators (symmetricLaws.outputSector sectors i j p)
            k r c m z ≫
            symmetricLaws.tensorMap ((symmetricLaws.fusionDecomposition sectors i j).incl p)
              (𝟙 (sectors.rep k))) := by
  unfold pathL leftDecomposition SectorRepresentatives.SectorDecomposition.tensorRight
  refine SectorRepresentatives.SectorDecomposition.column_combine_weighted
    (fun p : symmetricLaws.FusionBasisIndex sectors i j => symmetricLaws.pairObj sectors
      (symmetricLaws.outputSector sectors i j p) k)
    (fun p => symmetricLaws.tensorMap ((symmetricLaws.fusionDecomposition sectors i j).incl p)
      (𝟙 (sectors.rep k))) _
    (fun p => symmetricLaws.fusionDecomposition sectors (symmetricLaws.outputSector sectors i j p) k) _ _ _ _ m
    (fun p => FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p)) (fun p r =>
      (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators)
    (fun p r q h => (symmetricLaws.entryIndex sectors (symmetricLaws.outputSector sectors i j p) k q
      (Fin.cast (congrArg (sectors.d cylinders) h) z) r c).eval tensorators)

theorem pathR_expand (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathR sectors tensorators i j k a b c m z =
      ∑ p : symmetricLaws.FusionBasisIndex sectors j k, ∑ r : FiberIndex cylinders sectors
        (symmetricLaws.outputSector sectors j k p),
        (symmetricLaws.entryIndex sectors j k p r b c).eval tensorators •
          (symmetricLaws.tensoratorComponent sectors tensorators i (symmetricLaws.outputSector sectors j k
            p) a r m z ≫
            symmetricLaws.tensorMap (𝟙 (sectors.rep i)) ((symmetricLaws.fusionDecomposition sectors j k).incl
              p)) := by
  unfold pathR rightDecomposition SectorRepresentatives.SectorDecomposition.tensorLeft
  refine SectorRepresentatives.SectorDecomposition.column_combine_weighted
    (fun p : symmetricLaws.FusionBasisIndex sectors j k => symmetricLaws.pairObj sectors i
      (symmetricLaws.outputSector sectors j k p))
    (fun p => symmetricLaws.tensorMap (𝟙 (sectors.rep i)) ((symmetricLaws.fusionDecomposition sectors j
      k).incl p)) _
    (fun p => symmetricLaws.fusionDecomposition sectors i (symmetricLaws.outputSector sectors j k p)) _ _ _ _ m
    (fun p => FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j k p)) (fun p r =>
      (symmetricLaws.entryIndex sectors j k p r b c).eval tensorators)
    (fun p r q h => (symmetricLaws.entryIndex sectors i (symmetricLaws.outputSector sectors j k p) q
      (Fin.cast (congrArg (sectors.d cylinders) h) z) a r).eval tensorators)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
