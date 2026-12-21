module

public import Wormholes.KetBordismDisjointUnion

/-!
# Boundary identifications for partial duality of a disjoint union

Apply (3.31) to the disjoint union or apply it to each bordism
first. The resulting boundary identifications agree by naturality
of the symmetry and associativity of the tensorator for conjugation.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

namespace BoundaryGeometry.ConjugationLaws

variable {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)}
  (h : boundaryGeometry.ConjugationLaws conj)

/-- Compare the two boundary identifications after passing the last outgoing component to the incoming boundary. -/
theorem dualizeRightOutput_boundaryIso (b : h.KetLaws) (A B X C D : Obj) :
    boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B C))
      (boundaryGeometry.toConjugateKetBoundary (disjointUnion.obj A X) D))
      (boundaryOps.comp (boundaryOps.assoc (disjointUnion.obj B C) D (kets.bar (disjointUnion.obj A X)))
        (boundaryOps.comp (boundaryOps.pair (boundaryOps.reassoc B C D) (boundaryOps.ident (kets.bar
          (disjointUnion.obj A X))))
          (h.ketTensorIso A B X (disjointUnion.obj C D)))) =
    boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B C))
      (b.iso (boundaryOps.reassoc A X (kets.bar D))))
      (boundaryOps.comp (h.ketTensorIso A B (disjointUnion.obj X (kets.bar D)) C)
        (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj B (kets.bar A)))
          (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident C) (boundaryGeometry.toConjugateKetBoundary
            X D)) (boundaryOps.assoc C D (kets.bar X))))) := by
  apply boundaryGeometry.carrier.ext
  intro z
  obtain ⟨z | z, rfl⟩ :=
    (boundaryGeometry.carrier.tensor (disjointUnion.obj B (kets.bar A))
      (disjointUnion.obj (disjointUnion.obj C D) (kets.bar X))).symm.surjective z
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor B (kets.bar A)).symm.surjective z
    · simp [ketTensorIso, ketPermutation, h.toConjugateKetBoundary, boundaryGeometry.carrier.comp,
        boundaryGeometry.carrier.ident]
    · simp [ketTensorIso, ketPermutation, h.toConjugateKetBoundary, boundaryGeometry.carrier.comp,
        boundaryGeometry.carrier.ident]
      have he := congrArg
        (fun u => boundaryGeometry.carrier.map u
          ((boundaryGeometry.carrier.tensor (kets.bar A) (disjointUnion.obj (kets.bar X)
            (kets.bar (kets.bar D)))).symm
            (Sum.inl z))) (b.assoc A X (kets.bar D))
      simpa [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he.symm
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor (disjointUnion.obj C D)
      (kets.bar X)).symm.surjective z
    · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor C D).symm.surjective z
      · simp [ketTensorIso, ketPermutation, h.toConjugateKetBoundary, boundaryGeometry.carrier.comp,
          boundaryGeometry.carrier.ident]
      · simp [ketTensorIso, ketPermutation, h.toConjugateKetBoundary, boundaryGeometry.carrier.comp,
          boundaryGeometry.carrier.ident]
        have he := congrArg
          (fun u => boundaryGeometry.carrier.map u
            ((boundaryGeometry.carrier.tensor (kets.bar A) (disjointUnion.obj (kets.bar X)
              (kets.bar (kets.bar D)))).symm
              (Sum.inr ((boundaryGeometry.carrier.tensor (kets.bar X) (kets.bar (kets.bar D))).symm
                (Sum.inr (boundaryGeometry.carrier.map (boundaryOps.double D) z)))))) (b.assoc A X (kets.bar D))
        simpa [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he.symm
    · simp [ketTensorIso, ketPermutation, h.toConjugateKetBoundary, boundaryGeometry.carrier.comp,
        boundaryGeometry.carrier.ident]
      have he := congrArg
        (fun u => boundaryGeometry.carrier.map u
          ((boundaryGeometry.carrier.tensor (kets.bar A) (disjointUnion.obj (kets.bar X)
            (kets.bar (kets.bar D)))).symm
            (Sum.inr ((boundaryGeometry.carrier.tensor (kets.bar X) (kets.bar (kets.bar D))).symm
              (Sum.inl z))))) (b.assoc A X (kets.bar D))
      simpa [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he.symm

end BoundaryGeometry.ConjugationLaws
end Wormholes.TracePairingData.BoundaryOps
