module

public import Wormholes.PowerInsertion
public import Wormholes.MixedPowerDegreeZero
public import Wormholes.InsertionWithLeftFactor
public import Wormholes.InsertionWithRightFactor

/-!
# Insertions for a finite set of sectors

For each μ in s and each v ∈ ℂ^{d_μ} we use an insertion of the
factor μ. All the insertions act on the same family of objects
Yₐ. In the single-sector construction the indices are pairs of
degrees (a,n) and the objects are μ^⊗n ⊔ (μ^⊗a)ᵛ.

The distinguished index `empty` has one basis vector. At this
index the identity morphism and that vector give a kernel column
of norm one. This is the normalization of the auxiliary moments
used in the proof of (9.11).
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

/-- A single choice of the insertion for each sector in s, reused at
each occurrence of that sector in the equations. -/
structure SectorInsertions (s : Finset sectors.Index) where
  Label : Type
  obj : Label → ProjectorImage bordisms partitionFunction traceFolds
  ix : Label → Type
  [finite : ∀ a, Fintype (ix a)]
  hsProjector : ∀ a, (obj a).HSProjector
  diagrams : MorphismDiagrams obj ix hsProjector
  empty : Label
  [unitCoord : Unique (ix empty)]
  action : ∀ i ∈ s, (Fin (sectors.d cylinders i) → ℂ) → TensorInsertion symmetricLaws sectors (sectors.rep
    i) diagrams

attribute [instance] SectorInsertions.finite SectorInsertions.unitCoord

namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset sectors.Index} (insertions : symmetricLaws.SectorInsertions
  sectors s)

/-- Decompose Yₐ into simple summands. -/
def resolution (a : insertions.Label) : sectors.Resolution (insertions.obj a) :=
  Classical.choice (sectors.exists_resolution _ _ (insertions.hsProjector a).eq)

end SectorInsertions

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

attribute [local irreducible] mixedPowerDiagrams powerInsertion

/-- Powers of μ and its dual. Use v for insertion and its conjugate
in the adjoint formula. The two degrees both start at zero. -/
def singleSectorInsertions (i : sectors.Index) : symmetricLaws.SectorInsertions sectors {i} where
  Label := ℕ × ℕ
  obj := symmetricLaws.mixedPower sectors i
  ix := MixedPowerBasisIndex (sectors.d cylinders i)
  hsProjector := symmetricLaws.mixedPowerHSProjector sectors i
  diagrams := symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi
    (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh
  empty := (0,0)
  unitCoord := by
    change Unique (PowerBasisIndex (sectors.d cylinders i) 0 × PowerBasisIndex (sectors.d cylinders i) 0)
    exact ⟨⟨(Fin.elim0,Fin.elim0)⟩, fun _ => Subsingleton.elim _ _⟩
  action := by
    intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi
      (symmetricLaws.powerDualityTensorIdentity sectors i hi hh hs) hp hh


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
