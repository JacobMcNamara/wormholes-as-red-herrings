module

public import Wormholes.SectorInsertions

/-!
# All the requested letters in a single diagram system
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
variable {symmetricLaws sectors} {s t : Finset sectors.Index}
  (insertions₁ : symmetricLaws.SectorInsertions sectors s) (insertions₂ : symmetricLaws.SectorInsertions
    sectors t)

attribute [local irreducible] MorphismDiagrams.tensor TensorInsertion.withPrefix TensorInsertion.withSuffix

/-- Keep the left action for any overlap. For isolated sectors on
either side the new operation acts through all the other factors. -/
def union (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A)
    (boundaryOps.swap A B) = boundaryOps.ident (disjointUnion.obj A B))
    (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A
      B C)
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
      symmetricLaws.SectorInsertions sectors (s ∪ t) where
  Label := insertions₁.Label × insertions₂.Label
  obj d := symmetricLaws.prod (insertions₁.obj d.1) (insertions₂.obj d.2)
  ix d := insertions₁.ix d.1 × insertions₂.ix d.2
  hsProjector d := symmetricLaws.prodHSProjector (insertions₁.hsProjector d.1) (insertions₂.hsProjector d.2)
  diagrams := insertions₁.diagrams.tensor symmetricLaws insertions₂.diagrams
  empty := (insertions₁.empty,insertions₂.empty)
  unitCoord := by
    change Unique (insertions₁.ix insertions₁.empty × insertions₂.ix insertions₂.empty)
    exact ⟨⟨(default,default)⟩, fun _ => Subsingleton.elim _ _⟩
  action := by
    intro i h w
    by_cases ha : i ∈ s
    · exact (insertions₁.action i ha w).withSuffix (repHSProjector cylinders sectors i) insertions₂.diagrams
        (fun d => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₂.hsProjector d)
          (repHSProjector cylinders sectors i)
          hi hh (fun b => hs _ b _))
    · have hb := (Finset.mem_union.mp h).resolve_left ha
      exact (insertions₂.action i hb w).withPrefix (repHSProjector cylinders sectors i) insertions₁.diagrams
        (fun d => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₁.hsProjector d)
          (repHSProjector cylinders sectors i)
          hi hh (fun b => hs _ b _))

def restrict (h : t ⊆ s) : symmetricLaws.SectorInsertions sectors t where
  Label := insertions₁.Label
  obj := insertions₁.obj
  ix := insertions₁.ix
  hsProjector := insertions₁.hsProjector
  diagrams := insertions₁.diagrams
  empty := insertions₁.empty
  action i hi := insertions₁.action i (h hi)

end SectorInsertions

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include unitorLaws twistLaws tri hi hs hp hh in
/-- The ambient type of sectors can be infinite. There is a common
system for every finite selection, including the empty selection. -/
theorem finite_sectorInsertions (s : Finset sectors.Index) : Nonempty (symmetricLaws.SectorInsertions sectors
    s) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨(symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh
      (sectors.unitIndex spatial)).restrict
      (Finset.empty_subset _)⟩
  | @insert i s _ ih =>
    have h := (symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh i).union
      ih.some hi hs hh
    exact ⟨h.restrict (by simp)⟩


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
