module

public import Wormholes.EntryOp
public import Wormholes.KernelInterchange

/-!
# Pairwise commutation for the selected tensorator entries
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) =
    boundaryOps.ident (disjointUnion.obj A B))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
  (ha : insertions.GradedBasis twistLaws)
  (entryIndex₁ : symmetricLaws.TensoratorEntryIndex sectors) (he : entryIndex₁.sectorPair ∈ s)
  {O V : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => insertions.diagrams.kernelSpan cylinders dIntegral insertions.resolution

include tri hi hp hh ha

/-- The three letters in the second entry may all be moved past the first.
The intervening change of reference commutes by naturality. -/
theorem entryOp_commutes (entryIndex₂ : symmetricLaws.TensoratorEntryIndex sectors)
    (hf : entryIndex₂.sectorPair ∈ s) (x : 𝓥 O) :
    insertions.entryOp unitorLaws entryIndex₁ he o (insertions.entryOp unitorLaws entryIndex₂ hf o x) =
      insertions.entryOp unitorLaws entryIndex₂ hf o (insertions.entryOp unitorLaws entryIndex₁ he o x) := by
  simp only [entryOp.eq_def insertions unitorLaws entryIndex₂ hf o, TensorInsertion.fusionOp,
    LinearMap.comp_apply]
  erw [insertions.entryOp_take unitorLaws twistLaws tri hi hp hh ha entryIndex₁ he,
    insertions.entryOp_take unitorLaws twistLaws tri hi hp hh ha entryIndex₁ he,
    insertions.entryOp_natural unitorLaws entryIndex₁ he, insertions.entryOp_insertFactor unitorLaws twistLaws
      tri hi hp hh ha entryIndex₁ he]

/-- No mixed commutation hypotheses are needed. -/
theorem graded_commutes : insertions.ForwardCommutes unitorLaws := by
  intro entryIndex₁ f he hf p q
  have hx := insertions.entryOp_commutes unitorLaws twistLaws tri hi hp hh ha entryIndex₁ he
    (insertions.hsProjector insertions.empty) f hf
    (insertions.diagrams.vec cylinders dIntegral insertions.resolution p)
  simp only [insertions.entryOp_vec] at hx
  exact congrArg (fun z => z.val q) hx


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
