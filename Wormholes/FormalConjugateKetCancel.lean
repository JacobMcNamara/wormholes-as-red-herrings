module

public import Wormholes.FormalConjugateKetPermutation

/-! # Cancellation of four independent comparison maps across the permutation of ket outputs -/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (boundaryGeometry :
    boundaryOps.BoundaryGeometry)

theorem ketPermutation_cancel {A A' C C' V : Obj} (Y F : Obj)
    (u : boundaryOps.Iso A A') (v : boundaryOps.Iso C C') (m : boundaryOps.Iso (disjointUnion.obj A C) V) :
    boundaryOps.comp
      (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj Y F))
        (boundaryOps.comp m (boundaryOps.pair (boundaryGeometry.action.inv u) (boundaryGeometry.action.inv v))))
        (boundaryOps.ketPermutation Y A' F C'))
      (boundaryOps.pair (boundaryOps.pair (boundaryOps.ident Y) u) (boundaryOps.pair (boundaryOps.ident F) v)) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.ident (disjointUnion.obj Y F)) m)
        (boundaryOps.ketPermutation Y A F C) := by
  have hi {A A' : Obj} (u : boundaryOps.Iso A A') (x : boundaryGeometry.carrier.carrier A) :
      boundaryGeometry.carrier.map (boundaryGeometry.action.inv u) (boundaryGeometry.carrier.map u x) = x := by
    have he := congrArg (fun w => boundaryGeometry.carrier.map w x) (boundaryGeometry.action.inv_comp u)
    simpa only [boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident] using he
  apply boundaryGeometry.carrier.ext
  intro z
  obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor (disjointUnion.obj Y A)
    (disjointUnion.obj F C)).symm.surjective z
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor Y A).symm.surjective z <;>
      simp [ketPermutation, boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident, hi]
  · obtain ⟨z | z, rfl⟩ := (boundaryGeometry.carrier.tensor F C).symm.surjective z <;>
      simp [ketPermutation, boundaryGeometry.carrier.comp, boundaryGeometry.carrier.ident, hi]

end Wormholes.TracePairingData.BoundaryOps
