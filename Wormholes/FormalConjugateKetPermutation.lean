module

public import Wormholes.KetBordismDisjointUnion

/-!
# Naturality of boundary reassociation and the permutation of ket outputs

These identities concern arbitrary boundary isomorphisms. The faithful
carrier proves them by the corresponding permutations of disjoint sums.
-/

public section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

/-- The shuffle from `(A,B,C,D)` to `(A,C,B,D)` is natural in all four factors. -/
theorem ketPermutation_natural (boundaryGeometry : boundaryOps.BoundaryGeometry)
    {A A' B B' C C' D D' : Obj}
    (f : boundaryOps.Iso A A') (g : boundaryOps.Iso B B') (h : boundaryOps.Iso C C') (k : boundaryOps.Iso D D') :
    boundaryOps.comp (boundaryOps.ketPermutation A' B' C' D') (boundaryOps.pair (boundaryOps.pair f g)
      (boundaryOps.pair h k)) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.pair f h) (boundaryOps.pair g k))
        (boundaryOps.ketPermutation A B C D) := by
  apply boundaryGeometry.carrier.ext
  intro z
  obtain ⟨z | z, rfl⟩ :=
    (boundaryGeometry.carrier.tensor (disjointUnion.obj A B) (disjointUnion.obj C D)).symm.surjective z
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor A B).symm.surjective z <;>
      simp [ketPermutation, boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident]
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor C D).symm.surjective z <;>
      simp [ketPermutation, boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident]

/-- Reassociation from `A ⊔ (B ⊔ C)` to `(A ⊔ B) ⊔ C` is natural. -/
theorem reassoc_natural (boundaryGeometry : boundaryOps.BoundaryGeometry)
    {A A' B B' C C' : Obj}
    (f : boundaryOps.Iso A A') (g : boundaryOps.Iso B B') (h : boundaryOps.Iso C C') :
    boundaryOps.comp (boundaryOps.reassoc A' B' C') (boundaryOps.pair f (boundaryOps.pair g h)) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.pair f g) h) (boundaryOps.reassoc A B C) := by
  apply boundaryGeometry.carrier.ext
  intro z
  obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor A (disjointUnion.obj B C)).symm.surjective z
  · simp [boundaryGeometry.carrier.comp]
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor B C).symm.surjective z <;>
      simp [boundaryGeometry.carrier.comp]

end Wormholes.TracePairingData.BoundaryOps
