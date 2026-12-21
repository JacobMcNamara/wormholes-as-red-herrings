module

public import Wormholes.FiberTensor

/-!
# Column generators under projection inclusions
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}

open CategoryTheory Matrix
open scoped Classical Kronecker
open BoundaryOps.SymmetricLaws

set_option allowUnsafeReducibility true
attribute [local reducible] identityProjector

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)

/-- Including the target projection does not change its column generator. -/
theorem basisTensor_inclusion {i : sectors.Index} {X : ProjectorImage bordisms partitionFunction traceFolds}
    (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.basisTensor cylinders (i := i) (X := identityProjector partitionFunction traceFolds X.obj) a
      (f ≫ imageι partitionFunction traceFolds X) = sectors.basisTensor cylinders (i := i) (X := X) a f := by
  have hc : sectors.sectorKet cylinders (i := i) (X := identityProjector partitionFunction traceFolds X.obj)
      (f ≫ imageι partitionFunction traceFolds X) = sectors.sectorKet cylinders (i := i) (X := X) f :=
    Subtype.ext (f.property.2.1 _ _)
  exact congrArg (fun x : sectors.HSFromSector cylinders i X.obj =>
    (lp.single 2 (⟨i,a⟩ : sectors.SectorFiberIndex cylinders)
      ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • x) : sectors.extendedHilbert cylinders X.obj)) hc

end SectorRepresentatives

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

set_option synthInstance.maxHeartbeats 80000
/-- Each output row is unchanged by inclusion of the two target projections. -/
theorem fusionSummandVector_inclusion {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction
    traceFolds}
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y)
    (r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing i j) :
    symmetricLaws.fusionSummandVector sectors (i := i) (j := j) (X := identityProjector partitionFunction
      traceFolds X.obj)
      (Y := identityProjector partitionFunction traceFolds Y.obj)
      (f ≫ imageι partitionFunction traceFolds X) (g ≫ imageι partitionFunction traceFolds Y) r =
      symmetricLaws.fusionSummandVector sectors (i := i) (j := j) (X := X) (Y := Y) f g r := by
  have hc : sectors.sectorKet cylinders ((symmetricLaws.resolution sectors i j).incl r.1 ≫
      symmetricLaws.tensorMap (f ≫ imageι partitionFunction traceFolds X)
        (g ≫ imageι partitionFunction traceFolds Y)) =
      sectors.sectorKet cylinders ((symmetricLaws.resolution sectors i j).incl r.1 ≫
        symmetricLaws.tensorMap f g) := by
    rw [tensorMap, symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp]
    erw [← Category.assoc]
    apply Subtype.ext
    exact ((symmetricLaws.resolution sectors i j).incl r.1 ≫ symmetricLaws.tensorMap f g).property.2.1 _ _
  exact congrArg (fun x : sectors.HSFromSector cylinders (symmetricLaws.outputSector sectors i j r.1)
    (disjointUnion.obj X.obj Y.obj) =>
    (lp.single 2 (⟨symmetricLaws.outputSector sectors i j r.1,r.2⟩ : sectors.SectorFiberIndex cylinders)
      ((‖(repHSProjector cylinders sectors (symmetricLaws.outputSector sectors i j r.1)).ket‖ : ℂ)⁻¹ • x) :
      sectors.extendedHilbert cylinders (disjointUnion.obj X.obj Y.obj))) hc

/-- The tensor generator is unchanged by including both target projections. -/
theorem tensoratorOnBasis_inclusion (tensorators : symmetricLaws.TensoratorMatrices sectors)
    {i j : sectors.Index}
    {X Y : ProjectorImage bordisms partitionFunction traceFolds} (a : FiberIndex cylinders sectors i)
      (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) :
    symmetricLaws.tensoratorOnBasis sectors tensorators (i := i) (j := j)
      (X := identityProjector partitionFunction traceFolds X.obj)
      (Y := identityProjector partitionFunction traceFolds Y.obj) a b
      (f ≫ imageι partitionFunction traceFolds X) (g ≫ imageι partitionFunction traceFolds Y) =
      symmetricLaws.tensoratorOnBasis sectors tensorators (i := i) (j := j) (X := X) (Y := Y) a b f g := by
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun x => (symmetricLaws.entryIndex sectors i j r.1 r.2 a b).eval tensorators • x)
    (symmetricLaws.fusionSummandVector_inclusion sectors f g r)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
