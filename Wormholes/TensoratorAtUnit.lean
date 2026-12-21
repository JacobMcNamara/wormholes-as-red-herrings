module

public import Wormholes.TensoratorComponents
public import Wormholes.LinearSolutions

/-!
# The components of the tensorator at the unit

In (9.11) take one input to be the tensor unit ∅. The component is
the indicated unit isomorphism if the output sector and basis index
agree with the other input. It is zero otherwise.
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
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws)
  (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)

include ht in
/-- The components of φ_{∅,μ} in (9.11). -/
theorem tensoratorComponent_unitL (i : sectors.Index) (b : FiberIndex cylinders sectors i)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.tensoratorComponent sectors tensorators (sectors.unitIndex spatial) i (unitBasis cylinders
      sectors spatial) b m z =
      if hm : m = i then
        (if z.val = b.val then
          eqToHom (congrArg sectors.rep hm) ≫ (symmetricLaws.unitLSector sectors unitorLaws i).hom else 0)
      else 0 := by
  apply (symmetricLaws.fusionDecomposition sectors (sectors.unitIndex spatial) i).hom_ext_scalar cylinders
  intro p hp
  have hm : m = i := hp.trans (symmetricLaws.unitL_label sectors unitorLaws i p)
  clear hp
  subst m
  have hp : i = symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i p :=
    (symmetricLaws.unitL_label sectors unitorLaws i p).symm
  simp only [dite_true, eqToHom_refl, Category.id_comp]
  rw [symmetricLaws.tensoratorComponent_scalar sectors tensorators (sectors.unitIndex spatial) i
    (unitBasis cylinders sectors spatial) b i z p hp]
  have hentry := (symmetricLaws.unitLEquation_iff sectors unitorLaws i p
    (Fin.cast (congrArg (sectors.d cylinders) hp) z) b tensorators).mp
      (ht.1 i p (Fin.cast (congrArg (sectors.d cylinders) hp) z) b)
  rw [hentry]
  simp only [Fin.val_cast]
  by_cases hz : z.val = b.val
  · simp only [hz, ite_true]
    simp only [unitLMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
      Category.id_comp]
  · simp only [hz, ite_false, Limits.zero_comp, sectors.scalar_zero]

include ht in
/-- The components of φ_{μ,∅} in (9.11). -/
theorem tensoratorComponent_unitR (i : sectors.Index) (a : FiberIndex cylinders sectors i)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.tensoratorComponent sectors tensorators i (sectors.unitIndex spatial) a (unitBasis cylinders
      sectors spatial) m z =
      if hm : m = i then
        (if z.val = a.val then
          eqToHom (congrArg sectors.rep hm) ≫ (symmetricLaws.unitRSector sectors unitorLaws i).hom else 0)
      else 0 := by
  apply (symmetricLaws.fusionDecomposition sectors i (sectors.unitIndex spatial)).hom_ext_scalar cylinders
  intro p hp
  have hm : m = i := hp.trans (symmetricLaws.unitR_label sectors unitorLaws i p)
  clear hp
  subst m
  have hp : i = symmetricLaws.outputSector sectors i (sectors.unitIndex spatial) p :=
    (symmetricLaws.unitR_label sectors unitorLaws i p).symm
  simp only [dite_true, eqToHom_refl, Category.id_comp]
  rw [symmetricLaws.tensoratorComponent_scalar sectors tensorators i (sectors.unitIndex spatial) a
    (unitBasis cylinders sectors spatial) i z p hp]
  have hentry := (symmetricLaws.unitREquation_iff sectors unitorLaws i p
    (Fin.cast (congrArg (sectors.d cylinders) hp) z) a tensorators).mp
      (ht.2.1 i p (Fin.cast (congrArg (sectors.d cylinders) hp) z) a)
  rw [hentry]
  simp only [Fin.val_cast]
  by_cases hz : z.val = a.val
  · simp only [hz, ite_true]
    simp only [unitRMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
      Category.id_comp]
  · simp only [hz, ite_false, Limits.zero_comp, sectors.scalar_zero]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
