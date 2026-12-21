module

public import Wormholes.SectorInsertions
public import Wormholes.MorphismKernel
public import Wormholes.TestPairing

/-!
# A normalized kernel column for the tensorator equations

At the distinguished index, take the identity morphism and the
vector 1 in the one-dimensional coordinate space. Evaluation sends
the identity to the identity. Thus the kernel takes value 1 on
this pair of equal indices. This supplies the normalized vector
for the moment argument.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {s : Finset sectors.Index} (insertions : symmetricLaws.SectorInsertions sectors s)

/-- The identity and 1 at the distinguished index. -/
def identityIndex : insertions.diagrams.KernelIndex (insertions.obj insertions.empty) where
  label := insertions.empty
  morphism := 𝟙 _
  vector := fun _ => 1

abbrev test := insertions.diagrams.testOf cylinders insertions.resolution (insertions.resolution
    insertions.empty)

abbrev matrix := insertions.diagrams.matrix cylinders (symmetricLaws.integralSectorDimensions sectors)
    insertions.resolution

theorem identityIndex_kernel : insertions.matrix.kernel (insertions.test insertions.identityIndex)
    (insertions.test insertions.identityIndex) = 1 := by
  rw [insertions.diagrams.testOf_kernel]
  change star (fun _ : insertions.ix insertions.empty => (1 : ℂ)) ⬝ᵥ
    (insertions.diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) insertions.resolution
      insertions.empty insertions.empty
      (imageDagger partitionFunction traceFolds (𝟙 (insertions.obj insertions.empty)) ≫ 𝟙 _)).mulVec (fun _ =>
        1) = 1
  rw [imageDagger_id, Category.id_comp]
  have he : insertions.diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors)
    insertions.resolution insertions.empty insertions.empty
      (𝟙 (insertions.obj insertions.empty)) = 1 := by
    apply (insertions.diagrams.evaluates cylinders (symmetricLaws.integralSectorDimensions sectors)
      insertions.resolution insertions.empty insertions.empty
      (𝟙 (insertions.obj insertions.empty))).unique
    exact ⟨⟨_, insertions.diagrams.identity insertions.empty⟩, fun p hp =>
      insertions.diagrams.gram insertions.empty insertions.empty p hp _ (insertions.diagrams.identity
        insertions.empty)⟩
  rw [he, Matrix.one_mulVec, dotProduct, Fintype.sum_unique]
  simp

theorem identityIndex_normalized :
    insertions.matrix.statePairing insertions.test (Finsupp.single insertions.identityIndex 1)
      (Finsupp.single insertions.identityIndex 1) = 1 := by
  rw [MatrixDiagrams.statePairing_single, insertions.identityIndex_kernel, Complex.one_re]

theorem state_positive (p : insertions.diagrams.KernelIndex (insertions.obj insertions.empty) →₀ ℝ) :
    0 ≤ insertions.matrix.statePairing insertions.test p p :=
  insertions.matrix.statePairing_nonneg insertions.test p

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
