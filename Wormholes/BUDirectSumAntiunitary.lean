module

public import Wormholes.BUCoherentTensorators
public import Wormholes.SourceReconstruction
public import Wormholes.BUFiberEntityPair

/-!
# The canonical antiunitary 𝒯̂_A in the coordinates of (9.10)

Write ℋ̃_A as the Hilbert direct sum of ℋ_A^μ ⊗ ℂ^{d_μ}. The solution
of the tensorator equations defines a QFT on these spaces. Its
antiunitary (4.11) acts from the whole of ℋ̃_A to ℋ̃_{Ā}. We record
naturality for bordisms, the square, and the coefficient identity
for |C_A(t)⟩. None of these statements assumes preservation of
individual summands.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 230000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (tensorators : symmetricLaws.TensoratorMatrices sectors)
  (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws)
variable {A B : Obj}

local notation "M" => symmetricLaws.fiberTheory sectors boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
  tensorators hT
local notation "L" => symmetricLaws.toGluingIdentities
local notation "realization" => QFTWithSpinStatistics.realization M (BoundaryOps.GluingIdentities.isomorphismsOnCylinders
  L)

/-- The map 𝒯̂_A : ℋ̃_A → ℋ̃_{Ā} of the constructed theory. -/
def directSum𝒯 (A : Obj) : sectors.extendedHilbert cylinders A ≃ₗᵢ⋆[ℂ] sectors.extendedHilbert cylinders
    (kets.bar A) :=
  (realization).𝒯 A

theorem directSum𝒯_natural (f : bordisms.Hom A B) (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberOp cylinders ((L).presentation.conjugate.conj f) (directSum𝒯 symmetricLaws boundaryGeometry
      sectors tensorators hT A x) =
      directSum𝒯 symmetricLaws boundaryGeometry sectors tensorators hT B (sectors.fiberOp cylinders f x) :=
  (realization).𝒯_natural f x

theorem directSum𝒯_square (A : Obj) (x : sectors.extendedHilbert cylinders A) :
    directSum𝒯 symmetricLaws boundaryGeometry sectors tensorators hT (kets.bar A)
      (directSum𝒯 symmetricLaws boundaryGeometry sectors tensorators hT A x) =
      sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.double A) x :=
  (M).𝒯_square (L).isomorphismsOnCylinders A x

theorem directSum𝒯_coefficient (A : Obj) (t : ℝ) (ht : 0 < t) (x y : sectors.extendedHilbert cylinders A) :
    inner ℂ ((symmetricLaws.fiberHilbertPair sectors tensorators A (kets.bar A)).pure y
      (directSum𝒯 symmetricLaws boundaryGeometry sectors tensorators hT A x))
      (sectors.fiberOp cylinders (kets.ketBordism A A (cylinders.cyl A t))
        (sectors.emptyBasisTensor cylinders spatial)) =
    inner ℂ y (sectors.fiberOp cylinders (cylinders.cyl A t) x) := by
  refine (congrArg (fun v => inner ℂ
    ((symmetricLaws.fiberHilbertPair sectors tensorators A (kets.bar A)).pure y (directSum𝒯 symmetricLaws
      boundaryGeometry sectors tensorators hT A x))
    (sectors.fiberOp cylinders (kets.ketBordism A A (cylinders.cyl A t)) v))
      (sectors.fiberEvolution_one cylinders spatial).symm).trans ?_
  exact kets.antiunitary_coefficient (realization).evolution (realization).gradedTensor.toFactorization (realization).snake A t ht x y

end Wormholes.TracePairingData.CBU
