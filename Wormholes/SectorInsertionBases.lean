module

public import Wormholes.InsertionBasisLeftFactor
public import Wormholes.InsertionBasisRightFactor
public import Wormholes.PowerInsertionBasis
public import Wormholes.UnitInsertionBasis

/-!
# Complete coordinate bases for arbitrary finite selections of sectors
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

/-- For each selected sector μ insert the standard basis vectors of
𝒵(μ) = ℂ^{d_μ}. The insertions are isometries with orthogonal ranges
and their range projections sum to the identity in the pairing. -/
def HasOrthonormalInsertions : Prop :=
  ∀ (i : sectors.Index) (hi : i ∈ s),
    OrthonormalInsertions (fun c : Fin (sectors.d cylinders i) => insertions₁.action i hi (Pi.single c 1))
      (repHSProjector cylinders sectors i)

theorem orthonormal_restrict (h : r ⊆ s) (ha : insertions₁.HasOrthonormalInsertions) :
    (insertions₁.restrict h).HasOrthonormalInsertions :=
  fun i hi => ha i (h hi)

attribute [local irreducible] MorphismDiagrams.tensor TensorInsertion.withPrefix TensorInsertion.withSuffix

theorem orthonormal_union
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A)
      (boundaryOps.swap A B) = boundaryOps.ident (disjointUnion.obj A B))
    (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A
      B C)
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (ha : insertions₁.HasOrthonormalInsertions) (hb : insertions₂.HasOrthonormalInsertions) :
    (insertions₁.union insertions₂ hi hs hh).HasOrthonormalInsertions := by
  intro i h
  let k := repHSProjector cylinders sectors i
  by_cases h₁ : i ∈ s
  · have hv : ∀ a, symmetricLaws.DualityTensorIdentity (insertions₂.hsProjector a) k :=
      fun a => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₂.hsProjector a) k hi hh (fun b =>
        hs _ b _)
    let f := fun c : Fin (sectors.d cylinders i) => insertions₁.action i h₁ (Pi.single c 1)
    have hu := OrthonormalInsertions.withSuffix_of_prefix f k insertions₂.diagrams hv
      (OrthonormalInsertions.withPrefix f k insertions₂.diagrams hv (ha i h₁))
    simp only [union, h₁, ↓reduceDIte]
    exact hu
  · have h₂ := (Finset.mem_union.mp h).resolve_left h₁
    have hv : ∀ a, symmetricLaws.DualityTensorIdentity (insertions₁.hsProjector a) k :=
      fun a => symmetricLaws.dualityTensorIdentity_of_cylinder (insertions₁.hsProjector a) k hi hh (fun b =>
        hs _ b _)
    let f := fun c : Fin (sectors.d cylinders i) => insertions₂.action i h₂ (Pi.single c 1)
    have hu := OrthonormalInsertions.withPrefix f k insertions₁.diagrams hv (hb i h₂)
    simp only [union, h₁, ↓reduceDIte]
    exact hu

end SectorInsertions

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

attribute [local irreducible] mixedPowerDiagrams powerInsertion

theorem singleton_orthonormal (i : sectors.Index) : (symmetricLaws.singleSectorInsertions sectors unitorLaws
    twistLaws tri hi hs hp hh i).HasOrthonormalInsertions := by
  intro a ha
  rw [Finset.mem_singleton] at ha
  subst a
  exact symmetricLaws.powerInsertion_orthonormal sectors unitorLaws twistLaws i tri hi
    (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh

include unitorLaws twistLaws tri hi hs hp hh in
theorem finite_orthonormalInsertions (s : Finset sectors.Index) : ∃ insertions₁ :
    symmetricLaws.SectorInsertions sectors s, insertions₁.HasOrthonormalInsertions := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨(symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh
      (sectors.unitIndex spatial)).restrict
      (Finset.empty_subset _), fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨insertions₁,hA⟩ := ih
    let B := symmetricLaws.singleSectorInsertions sectors unitorLaws twistLaws tri hi hs hp hh i
    have hB : B.HasOrthonormalInsertions := symmetricLaws.singleton_orthonormal sectors unitorLaws twistLaws
      tri hi hs hp hh i
    have h : insert i s ⊆ ({i} : Finset sectors.Index) ∪ s := by simp
    exact ⟨_,(B.union insertions₁ hi hs hh).orthonormal_restrict h (B.orthonormal_union insertions₁ hi hs
      hh hB hA)⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
