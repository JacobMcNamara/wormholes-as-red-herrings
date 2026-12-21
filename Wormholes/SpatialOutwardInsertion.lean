module

public import Wormholes.SpatialOutwardGeometry

/-!
# Moving a right cylinder insertion to the left

Swapping the spectator past the ket bordism of the cylinder changes the right unit
to the left unit. Exchanging the two legs of that cylinder then gives
the conjugate cylinder with the same parameter.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.BordismGluing

open CategoryTheory TracePairingData

private theorem cycle_of_exchange {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
    [TopologicalSpace Closed] {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
    {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
      bordisms.CylinderSemigroup}
    {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (boundaryGeometry :
      boundaryOps.BoundaryGeometry)
    (A : Obj) (f : bordisms.Hom A A) (g c d : bordisms.Hom (kets.bar A) (kets.bar A))
    (hu : boundaryOps.comp (boundaryOps.swap (kets.bar A) spatial.empty) (boundaryOps.unitR (kets.bar A)) =
      boundaryOps.unitL (kets.bar A))
    (he : boundaryOps.post (boundaryOps.exchange A) (kets.ketBordism A A f) = kets.ketBordism (kets.bar A)
      (kets.bar A) g) :
    boundaryOps.post (boundaryOps.comp (boundaryOps.pair (boundaryOps.exchange A)
      (boundaryOps.ident (kets.bar A)))
        (boundaryOps.swap (kets.bar A) (disjointUnion.obj A (kets.bar A)))) (boundaryOps.insertRight A f c d) =
      boundaryOps.insertLeft (kets.bar A) g c d := by
  rw [BoundaryOps.insertRight, BoundaryOps.insertLeft, boundaryGeometry.action.comp,
    boundaryGeometry.action.natural (boundaryGeometry.swap c (kets.ketBordism A A
      f)), ← boundaryGeometry.action.comp, hu,
    ← boundaryGeometry.action.post_comp, boundaryGeometry.action.pair, boundaryGeometry.action.ident, he]

universe w u v i j c

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
  {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

private theorem unitR_swap (A : Boundary.{w} Component) :
    (show A ⟶ A.sum (Boundary.empty Component) from Boundary.unitR A) ≫
      Boundary.swap A (Boundary.empty Component) = Boundary.unitL A := by
  rw [← unitL_swap, Category.assoc, Boundary.swap_square, Category.comp_id]

variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)
  (h : gluing.Coherent)

local notation "boundaryOperations" => gluing.ops K ht hc

include h in
theorem cycle_insert (A : Boundary.{w} Component) (s : ℝ) (hs : 0 < s)
    (c d : BordismIsoClass boundaryFunctor hermitianData (conjugateBoundary A) (conjugateBoundary A)) :
    (boundaryOperations).post ((boundaryOperations).comp ((boundaryOperations).pair
      ((boundaryOperations).exchange A) ((boundaryOperations).ident (conjugateBoundary A)))
        ((boundaryOperations).swap (conjugateBoundary A) (A.sum (conjugateBoundary A))))
          ((boundaryOperations).insertRight A (K.cyl A s) c d) =
      (boundaryOperations).insertLeft (conjugateBoundary A) (K.cyl (conjugateBoundary A) s) c d := by
  refine cycle_of_exchange (gluing.geometry K ht hc h) A (K.cyl A s) (K.cyl (conjugateBoundary A) s)
    c d (unitR_swap (conjugateBoundary A)) ?_
  have he := Boundary.HermitianData.exchange hermitianLaws rfl (gluing.partialDuality K ht hc)
    (gluing.geometry K ht hc h) (gluing.compatible K ht hc h) A (K.atTime A s hs)
  rw [K.reflect, (gluing.conjugation K hc).cylinder] at he
  erw [K.cyl_pos _ _ hs, K.cyl_pos _ _ hs]
  exact he

end Wormholes.Spatial.Germ.Outward.BordismGluing
