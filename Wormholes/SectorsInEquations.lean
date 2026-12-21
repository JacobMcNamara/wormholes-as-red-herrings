module

public import Wormholes.FamilyUnion
public import Wormholes.TensorPolynomials

/-!
# The finite set of sector labels required for a collection of tensorator blocks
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

/-- Include both input labels and every output label of each selected
block, with no restriction on multiplicities. -/
def sectorsInEquations (s : Finset (sectors.Index × sectors.Index)) : Finset sectors.Index :=
  s.biUnion fun p =>
    insert p.1 (insert p.2 (Finset.univ.image (symmetricLaws.outputSector sectors p.1 p.2)))

theorem sectorsInEquations_left {s : Finset (sectors.Index × sectors.Index)} (p : sectors.Index × sectors.Index)
    (hp : p ∈ s) : p.1 ∈ symmetricLaws.sectorsInEquations sectors s :=
  Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_self ..⟩

theorem sectorsInEquations_right {s : Finset (sectors.Index × sectors.Index)} (p : sectors.Index × sectors.Index)
    (hp : p ∈ s) : p.2 ∈ symmetricLaws.sectorsInEquations sectors s :=
  Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩

theorem sectorsInEquations_output {s : Finset (sectors.Index × sectors.Index)}
    (p : sectors.Index × sectors.Index)
    (hp : p ∈ s) (e : symmetricLaws.FusionBasisIndex sectors p.1 p.2) : symmetricLaws.outputSector sectors
      p.1 p.2 e ∈ symmetricLaws.sectorsInEquations sectors s :=
  Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))⟩

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include unitorLaws twistLaws tri hi hs hp hh in
theorem insertions_for_sectorPairs (s : Finset (sectors.Index × sectors.Index)) :
    Nonempty (symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s)) :=
  symmetricLaws.finite_sectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
