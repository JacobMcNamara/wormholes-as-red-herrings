module

public import Wormholes.CylinderContractionOrders

/-!
# Deducing the second cylinder contraction from the first

After exchanging the two components of a ket, the boundary
identifications in the two gluing formulas differ by a twist
on each component. By (3.24) twisting both components of a
bordism from ∅ leaves its class unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry

open Filter
open scoped Topology

universe a u₀ v₀ w₀ r₀

variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj}
  {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData}
  {cylinders : bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
    {boundaryOps : BoundaryOps kets}
  (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {A B C X : Obj}

include boundaryGeometry

theorem relabel_gluing (u : boundaryOps.Iso A B) (x y : bordisms.Hom X A) :
    bordisms.comp (bordisms.dag (boundaryOps.post u x)) (boundaryOps.post u y) =
      bordisms.comp (bordisms.dag x) y := by
  have h := boundaryGeometry.action.comp_relabel u (bordisms.dag x) y
  rw [pre, bordisms.invol] at h
  exact h

theorem transfer_contraction (u : boundaryOps.Iso A B) (r : boundaryOps.Iso A A) (l v : boundaryOps.Iso B B)
    (h : boundaryOps.comp u r = boundaryOps.comp v (boundaryOps.comp l u)) (x : bordisms.Hom X A)
      (y : bordisms.Hom X B)
    (hxy : boundaryOps.post u x = y) (hv : boundaryOps.post v y = y) :
    bordisms.comp (bordisms.dag x) (boundaryOps.post r x) = bordisms.comp (bordisms.dag y)
      (boundaryOps.post l y) := by
  rw [← boundaryGeometry.relabel_gluing u x, ← boundaryGeometry.action.comp, h, boundaryGeometry.action.comp,
    boundaryGeometry.action.comp, hxy]
  have hh := boundaryGeometry.relabel_gluing v y (boundaryOps.post l y)
  rw [hv] at hh
  exact hh

theorem front_insert (A : Obj) (f c d : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.twist (disjointUnion.obj A (kets.bar A)))
      (boundaryOps.ident A)) (boundaryOps.insertLeft A f c d) =
      boundaryOps.insertLeft A f c d := by
  have h := boundaryGeometry.twist (kets.ketBordism A A f)
  rw [boundaryGeometry.twistLaws.empty, boundaryGeometry.action.pre_ident] at h
  rw [insertLeft, ← boundaryGeometry.action.post_comp, boundaryGeometry.action.pair,
    boundaryGeometry.action.ident, h]

/-- The second cylinder test follows at the conjugate boundary. -/
theorem right_cylinderIdentity_of_left (A : Obj) (J : ConjugationForContraction kets)
    (u : boundaryOps.Iso (disjointUnion.obj (kets.bar A) (disjointUnion.obj A (kets.bar A)))
      (disjointUnion.obj (disjointUnion.obj (kets.bar A) (kets.bar (kets.bar A))) (kets.bar A)))
    (h : boundaryOps.comp u (boundaryOps.exchangeOuterRight A (kets.bar A)) =
      boundaryOps.comp (boundaryOps.pair (boundaryOps.twist (disjointUnion.obj (kets.bar A)
        (kets.bar (kets.bar A)))) (boundaryOps.ident (kets.bar A)))
        (boundaryOps.comp (boundaryOps.exchangeOuterLeft (kets.bar A) (kets.bar (kets.bar A))) u))
    (hc : ∀ s : ℝ, 0 < s → ∀ c d : bordisms.Hom (kets.bar A) (kets.bar A),
      boundaryOps.post u (boundaryOps.insertRight A (cylinders.cyl A s) c d) =
        boundaryOps.insertLeft (kets.bar A) (cylinders.cyl (kets.bar A) s) c d)
    (ht : (boundaryGeometry.leftContraction (kets.bar A)).CylinderIdentity) :
    (boundaryGeometry.rightContraction J A).CylinderIdentity := by
  intro s t hs ht'
  exact (boundaryGeometry.transfer_contraction u _ _ _ h _ _ (hc s hs (cylinders.cyl (kets.bar A) t)
    (cylinders.cyl (kets.bar A) t))
    (boundaryGeometry.front_insert _ _ _ _)).trans (ht s t hs ht')

end Wormholes.TracePairingData.BoundaryOps.BoundaryGeometry
