module

public import Wormholes.GermSpacetimeRealize
public import Wormholes.GermRegionExterior

/-!
# Properties of the glued 𝓧-manifold

Record the pushout, injectivity of the two inclusions on the
compact regions, and the intersection along the common boundary.
The germs along the remaining components are preserved. These
components give the entire boundary and inherit its local model.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {A B D Q : StructuredRegion action}
open StructuredRegion
variable (f : D ⟶ A) (g : D ⟶ B)

structure Result (l : A ⟶ Q) (r : B ⟶ Q) : Prop where
  pushout : IsPushout f g l r
  inj_left : Function.Injective (Region.point l.val)
  inj_right : Function.Injective (Region.point r.val)
  overlap : ∀ (x : A.region.carrier) (y : B.region.carrier),
    Region.point l.val x = Region.point r.val y →
    x.val ∈ Region.image f.val ∧ y.val ∈ Region.image g.val
  exterior_left : Region.Exterior l.val (Region.image f.val)
  exterior_right : Region.Exterior r.val (Region.image g.val)
  boundary : frontier Q.region.carrier =
    Region.direct l.val (frontier A.region.carrier \ Region.image f.val) ∪
    Region.direct r.val (frontier B.region.carrier \ Region.image g.val)
  regular : ∀ {boundaryModel : Set ModelSpace}, BoundaryModel smoothModel boundaryModel A.region.carrier →
    BoundaryModel smoothModel boundaryModel B.region.carrier → BoundaryModel smoothModel boundaryModel
      Q.region.carrier

end Wormholes.Spatial.Germ.Spacetime
