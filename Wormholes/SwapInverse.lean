module

public import Wormholes.FusionMatrices

/-!
# Reversing a sector swap

The inverse law for geometric transpositions passes to the restricted
unitaries and their matrices. Reversing the boundary order therefore
gives the conjugate transpose, including all multiplicity indices.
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
  (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include inv

/-- The inverse law survives restriction to any two projections
represented by Hilbert arrows. -/
theorem swapIso_comp {X Y : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector)
    (y : Y.HSProjector) :
    (symmetricLaws.swapIso x y).hom ≫ (symmetricLaws.swapIso y x).hom = 𝟙 (symmetricLaws.prod X Y) := by
  have h := symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts
    (boundaryOps.swap Y.obj X.obj) (boundaryOps.swap X.obj Y.obj)
  rw [inv, symmetricLaws.ketBoundaryIsos.postFamily_ident partitionFunction symmetricLaws.posts] at h
  apply Subtype.ext
  funext A
  ext w
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap Y.obj X.obj) A
    ((symmetricLaws.prod Y X).projector A ((symmetricLaws.swapIso x y).hom.val A w)) =
      (symmetricLaws.prod X Y).projector A w
  rw [(symmetricLaws.swapIso x y).hom.property.2.1]
  exact DFunLike.congr_fun (congrFun h.symm A) ((symmetricLaws.prod X Y).projector A w)

theorem swapSector_comp (i j : sectors.Index) :
    (symmetricLaws.swapSector sectors i j).hom ≫ (symmetricLaws.swapSector sectors j i).hom =
      𝟙 (symmetricLaws.pairObj sectors i j) :=
  symmetricLaws.swapIso_comp inv ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    ((sectors.rep j).hsProjector cylinders (sectors.minimal j))

theorem swapSector_reverse (i j : sectors.Index) :
    (symmetricLaws.swapSector sectors j i).hom = imageDagger partitionFunction traceFolds
      (symmetricLaws.swapSector sectors i j).hom := by
  rw [← symmetricLaws.swapSector_unitary sectors i j]
  apply (cancel_epi (symmetricLaws.swapSector sectors i j).hom).mp
  rw [symmetricLaws.swapSector_comp sectors inv, Iso.hom_inv_id]

theorem swapMatrix_comp (i j : sectors.Index) :
    symmetricLaws.swapMatrix sectors j i * symmetricLaws.swapMatrix sectors i j = 1 := by
  have h := (symmetricLaws.fusionDecomposition sectors i j).matrix_comp cylinders
    (symmetricLaws.fusionDecomposition sectors j i) (symmetricLaws.fusionDecomposition sectors i j)
    (symmetricLaws.swapSector sectors i j).hom (symmetricLaws.swapSector sectors j i).hom
  rw [symmetricLaws.swapSector_comp sectors inv, (symmetricLaws.fusionDecomposition sectors i j).matrix_id] at h
  exact h.symm

theorem swapMatrix_reverse (i j : sectors.Index) :
    symmetricLaws.swapMatrix sectors j i = (symmetricLaws.swapMatrix sectors i j).conjTranspose := by
  unfold swapMatrix
  rw [symmetricLaws.swapSector_reverse sectors inv i j, (symmetricLaws.fusionDecomposition sectors i
    j).matrix_dagger]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
