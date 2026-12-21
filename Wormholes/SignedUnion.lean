module

public import Wormholes.GradedBasis
public import Wormholes.InsertionBasisPhase
public import Wormholes.SectorPhase

/-!
# Combining letter systems with a prescribed grading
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
variable {symmetricLaws sectors} {s r : Finset sectors.Index} (insertions₁ : symmetricLaws.SectorInsertions
  sectors s) (insertions₂ : symmetricLaws.SectorInsertions sectors r)

attribute [local irreducible] MorphismDiagrams.tensor TensorInsertion.withSuffix

/-- Use a phase on the first label to correct the sign of letters on the second side. -/
def signedUnion {twistLaws : boundaryOps.TwistLaws} (χ : insertions₁.PhaseRule twistLaws)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A)
      (boundaryOps.swap A B) = boundaryOps.ident (disjointUnion.obj A B))
    (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A
      B C)
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
      symmetricLaws.SectorInsertions sectors (s ∪ r) where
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
      exact ((insertions₂.action i hb w).withPrefix (repHSProjector cylinders sectors i) insertions₁.diagrams
        (fun d => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₁.hsProjector d)
          (repHSProjector cylinders sectors i)
          hi hh (fun b => hs _ b _)))
        |>.phase (fun a => χ.value i a.1) ((χ.preserves i).prefix symmetricLaws insertions₂.diagrams)
          (fun _ => rfl)

theorem signed_orthonormal {twistLaws : boundaryOps.TwistLaws} (χ : insertions₁.PhaseRule twistLaws)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A)
      (boundaryOps.swap A B) = boundaryOps.ident (disjointUnion.obj A B))
    (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A
      B C)
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (ha : insertions₁.HasOrthonormalInsertions) (hb : insertions₂.HasOrthonormalInsertions) :
    (insertions₁.signedUnion insertions₂ χ hi hs hh).HasOrthonormalInsertions := by
  intro i h
  let k := repHSProjector cylinders sectors i
  by_cases h₁ : i ∈ s
  · have hv : ∀ a, symmetricLaws.DualityTensorIdentity (insertions₂.hsProjector a) k :=
      fun a => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₂.hsProjector a) k hi hh (fun b =>
        hs _ b _)
    let f := fun c : Fin (sectors.d cylinders i) => insertions₁.action i h₁ (Pi.single c 1)
    have hu := OrthonormalInsertions.withSuffix_of_prefix f k insertions₂.diagrams hv
      (OrthonormalInsertions.withPrefix f k insertions₂.diagrams hv (ha i h₁))
    simp only [signedUnion, h₁, ↓reduceDIte]
    exact hu
  · have h₂ := (Finset.mem_union.mp h).resolve_left h₁
    have hv : ∀ a, symmetricLaws.DualityTensorIdentity (insertions₁.hsProjector a) k :=
      fun a => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₁.hsProjector a) k hi hh (fun b =>
        hs _ b _)
    let f := fun c : Fin (sectors.d cylinders i) => insertions₂.action i h₂ (Pi.single c 1)
    have hu := OrthonormalInsertions.withPrefix f k insertions₁.diagrams hv (hb i h₂)
    simp only [signedUnion, h₁, ↓reduceDIte]
    exact OrthonormalInsertions.phase (fun c => (f c).withPrefix k insertions₁.diagrams hv) k
      (fun a => χ.value i a.1) ((χ.preserves i).prefix symmetricLaws insertions₂.diagrams)
      (fun a => χ.sq i a.1) (fun _ _ => rfl) hu

end SectorInsertions

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
