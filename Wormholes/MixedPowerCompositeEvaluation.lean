module

public import Wormholes.PowerDiagramDuality
public import Wormholes.PartialDualityProduct

/-!
# Evaluating a product after dualizing the first output

For mixed tensor powers we compute the matrix of a composite by
dualizing the corresponding factor in the matrix of the original
composite.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

variable (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n)) (n m : ℕ)


theorem mixedPowers_dualizeFirstOutput (f : symmetricLaws.powerObj sectors i m ⟶
    symmetricLaws.powerObj sectors i (n+1)) :
    transposeFirstFactor (sectors.d cylinders i) n m ((symmetricLaws.mixedPowers sectors twistLaws i T
      T').transfer (.inl (n+1)) (.inl m)
      ((T m).decomposition.operator cylinders (T (n+1)).decomposition f)) =
    (symmetricLaws.mixedPowers sectors twistLaws i T T').transfer (.inl n) (.inr m)
      ((T' m).decomposition.operator cylinders (T n).decomposition (symmetricLaws.dualizeFirstOutput
        (symmetricLaws.powerHSProjector sectors i n)
        (sectorHSProjector (cylinders := cylinders) sectors i) (symmetricLaws.powerHSProjector sectors i m)
          f)) := by
  let A := (symmetricLaws.powerPrefix sectors twistLaws i).leading
  have he := A.transfer_old (symmetricLaws.sectorHSProjector_inner sectors i) sectors T T' (n+1) m f
  exact (congrArg (transposeFirstFactor (sectors.d cylinders i) n m) he).trans
    (A.transfer_dualizeFirstOutput (symmetricLaws.sectorHSProjector_inner sectors i) sectors T T' n m f _
      (symmetricLaws.mixedPowers_evaluates sectors twistLaws i T n m f)).symm

theorem mixedPowers_transfer_product {O : ProjectorImage bordisms partitionFunction traceFolds}
    (o : O.HSProjector) (resolution : sectors.Resolution O)
    (h : symmetricLaws.prod O (symmetricLaws.dualObj (sectorHSProjector (cylinders := cylinders) sectors i)) ⟶ O)
    (f : O ⟶ symmetricLaws.powerObj sectors i n) (g : O ⟶ symmetricLaws.powerObj sectors i m) :
    transposeFirstFactor (sectors.d cylinders i) n m ((symmetricLaws.mixedPowers sectors twistLaws i T
      T').transfer (.inl (n+1)) (.inl m)
      (resolution.decomposition.operator cylinders (T (n+1)).decomposition
        (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
          (sectorHSProjector (cylinders := cylinders) sectors i) o (h ≫ f)) *
        (resolution.decomposition.operator cylinders (T m).decomposition g)ᴴ)) =
    (symmetricLaws.mixedPowers sectors twistLaws i T T').transfer (.inl n) (.inr m)
      (resolution.decomposition.operator cylinders (T n).decomposition f * (resolution.decomposition.operator
        cylinders (T' m).decomposition
        (imageDagger partitionFunction traceFolds h ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          (sectorHSProjector (cylinders := cylinders) sectors i)))))ᴴ) := by
  erw [← resolution.decomposition.operator_dagger cylinders (T m).decomposition,
    ← (T m).decomposition.operator_comp cylinders resolution.decomposition (T (n+1)).decomposition,
    ← resolution.decomposition.operator_dagger cylinders (T' m).decomposition,
    ← (T' m).decomposition.operator_comp cylinders resolution.decomposition (T n).decomposition,
    symmetricLaws.mixedPowers_dualizeFirstOutput, symmetricLaws.dualizeFirstOutput_comp]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
