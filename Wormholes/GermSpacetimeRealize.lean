module

public import Wormholes.GermSpacetimeSpan

/-!
# Gluing along an embedded common boundary

Assume that the two maps are injective on the compact subset
and that the regions lie on complementary sides there. Construct
the smooth transition map, the ambient manifold and the germ
of 𝓧-structure on the union.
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
  {A B D : StructuredRegion action}
open StructuredRegion
variable (f : D ⟶ A) (g : D ⟶ B)


structure Realized where
  change : Map (Region.image f.val) (Region.image g.val)
  smooth : change.Smooth smoothModel smoothModel
  chart : Join change A.region.carrier B.region.carrier
  fill : ∀ᶠ x in 𝓝ˢ (Region.image f.val),
    x ∈ A.region.carrier ∨ change.partialHomeomorph x ∈ B.region.carrier
  xStructure : SectionGerm (sheaves chart.ambient) chart.chart.support
  glued : Joined f g chart xStructure
  unique : ∀ z, Joined f g chart z → z = xStructure

def realize [LocallyCompactSpace ModelSpace] (hf : Function.Injective (Region.point f.val))
    (hg : Function.Injective (Region.point g.val)) (hne : D.region.carrier.Nonempty)
    (h : Region.Facing f.val g.val) : Realized f g := by
  let k := Region.attach f.val g.val hf hg hne
  let p := k.choose
  let hp : p.Smooth smoothModel smoothModel := k.choose_spec.choose
  have he := k.choose_spec.choose_spec
  have hl := Region.facing_images f.val g.val hf hg h p hp he
  let q := (exists_join hp A.region.compact B.region.compact (Region.image_compact f.val)
    (Region.image_subset f.val) (Region.image_subset g.val)
    (Region.image_nonempty f.val hne) (hl.mono fun _ hx => hx.2)).some
  have hu := join_unique f g hf hg q hp he
  exact ⟨p,hp,q,hl.mono (fun _ hx => hx.1),hu.exists.choose,hu.exists.choose_spec,
    fun _ hz => hu.unique hz hu.exists.choose_spec⟩

namespace Realized
variable {f g} (q : Realized f g)

def region : StructuredRegion action :=
  piece action (q.chart.chart.compact A.region.compact B.region.compact) q.xStructure

def left : A ⟶ q.region := q.glued.choose
def right : B ⟶ q.region := q.glued.choose_spec.choose

theorem left_val : q.left.val = q.chart.leftLeg A.region.compact B.region.compact :=
  q.glued.choose_spec.choose_spec.1

theorem right_val : q.right.val = q.chart.rightLeg A.region.compact B.region.compact :=
  q.glued.choose_spec.choose_spec.2.1

theorem pushout : IsPushout f g q.left q.right := q.glued.choose_spec.choose_spec.2.2

theorem gluingSubset_interior :
    q.chart.chart.left '' Region.image f.val ⊆ interior q.chart.chart.support :=
  q.chart.chart.gluingSubset_interior (Region.image_subset f.val) q.fill

theorem boundary : frontier q.chart.chart.support =
    q.chart.chart.left '' (frontier A.region.carrier \ Region.image f.val) ∪
    q.chart.chart.right '' (frontier B.region.carrier \ Region.image g.val) :=
  q.chart.chart.frontier_eq A.region.compact B.region.compact (Region.image_subset f.val)
    (Region.image_subset g.val) q.fill

theorem regular {boundaryModel : Set ModelSpace} (ha : BoundaryModel smoothModel boundaryModel A.region.carrier)
    (hb : BoundaryModel smoothModel boundaryModel B.region.carrier) : BoundaryModel smoothModel boundaryModel
      q.region.region.carrier :=
  q.chart.chart.boundaryModel q.chart.fl q.chart.il q.chart.fr q.chart.ir
    A.region.compact B.region.compact (Region.image_subset f.val)
    (Region.image_subset g.val) q.fill ha hb

end Realized

end Wormholes.Spatial.Germ.Spacetime
