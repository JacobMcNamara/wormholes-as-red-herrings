module

public import Wormholes.PathRotation

/-!
# Rotating a left-associated path

Move the final simple input past each occurrence of the first two
inputs. Naturality and exchange give the resulting right-associated path
without any additional assumption on the inverse boundary relabeling.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Moving the last input to the front contributes the product of its
two exchange signs. -/
theorem pathL_swap (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) (i j k : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (c : FiberIndex cylinders sectors k)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathL sectors tensorators i j k a b c m z ≫
      (symmetricLaws.swapIso (symmetricLaws.pairHSProjector sectors i j)
      (repHSProjector cylinders sectors k)).hom =
      (symmetricLaws.exchangeSign sectors twistLaws k i * symmetricLaws.exchangeSign sectors twistLaws k j)
        • symmetricLaws.pathR sectors tensorators k i j c a b m z := by
  rw [symmetricLaws.pathL_expand, symmetricLaws.pathR_expand]
  simp only [Preadditive.sum_comp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hn : symmetricLaws.tensorMap ((symmetricLaws.fusionDecomposition sectors i j).incl p)
    (𝟙 (sectors.rep k)) ≫
        (symmetricLaws.swapIso (symmetricLaws.pairHSProjector sectors i j)
          (repHSProjector cylinders sectors k)).hom =
      (symmetricLaws.swapSector sectors (symmetricLaws.outputSector sectors i j p) k).hom ≫
        symmetricLaws.tensorMap (𝟙 (sectors.rep k)) ((symmetricLaws.fusionDecomposition sectors i j).incl p) :=
    symmetricLaws.swapIso_natural (repHSProjector cylinders sectors (symmetricLaws.outputSector sectors i j p))
      (repHSProjector cylinders sectors k)
      (symmetricLaws.pairHSProjector sectors i j) (repHSProjector cylinders sectors k)
        ((symmetricLaws.fusionDecomposition sectors i j).incl p) (𝟙 (sectors.rep k))
  apply Finset.sum_congr rfl
  intro r _
  erw [Linear.smul_comp, Category.assoc, hn, ← Category.assoc, symmetricLaws.tensoratorComponent_exchange
    sectors tensorators unitorLaws twistLaws ht,
    symmetricLaws.exchangeSign_comm sectors twistLaws (symmetricLaws.outputSector sectors i j p) k,
      symmetricLaws.exchangeSign_fusion,
    Linear.smul_comp, smul_comm]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
