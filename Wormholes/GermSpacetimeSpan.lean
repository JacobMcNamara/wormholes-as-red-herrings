module

public import Wormholes.GermSpacetimeGlue
public import Wormholes.GermRegionAttach

/-!
# Identifying the two images of the common boundary

The boundary identifications give an isomorphism of germs
between the two images. The diagram of underlying maps commutes
on a neighborhood. For the sheaf of sets the result is a unique
germ of 𝓧-structure on the union satisfying the two restrictions.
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
local notation "P" => rule smoothModel
variable (f : D ⟶ A) (g : D ⟶ B)


variable (hf : Function.Injective (Region.point f.val))
  (hg : Function.Injective (Region.point g.val))
  {p : Map (Region.image f.val) (Region.image g.val)}
  (q : Join p A.region.carrier B.region.carrier)

/-- Identify the common region with its image under the first embedding into the ambient manifold. -/
def gluingSubsetIso :
    D.region ≅ Region.piece P (i := q.ambient) (q.chart.left '' Region.image f.val)
      ((Region.image_compact f.val).image_of_continuousOn
        (q.chart.left.continuousOn.mono ((Region.image_subset f.val).trans q.chart.first))) :=
  Region.rangeIso f.val hf ≪≫ GluingChart.imageIso (X := spaces smoothModel)
    (i := A.region.index) (k := q.ambient) q.chart.left
    ((Region.image_subset f.val).trans q.chart.first) (Region.image_compact f.val) q.fl q.il

def Joined (z : SectionGerm (sheaves q.ambient) q.chart.support) : Prop :=
  ∃ (m : A ⟶ piece action (q.chart.compact A.region.compact B.region.compact) z)
    (n : B ⟶ piece action (q.chart.compact A.region.compact B.region.compact) z),
    m.val = q.leftLeg A.region.compact B.region.compact ∧
    n.val = q.rightLeg A.region.compact B.region.compact ∧ IsPushout f g m n

theorem join_unique (hp : p.Smooth smoothModel smoothModel)
    (he : (Region.rangeIso f.val hf).hom ≫
        (Region.ofEtale (A := Region.piece P (Region.image f.val) (Region.image_compact f.val))
          (B := Region.piece P (Region.image g.val) (Region.image_compact g.val)) p hp).hom =
      (Region.rangeIso g.val hg).hom) :
    ∃! z : SectionGerm (sheaves q.ambient) q.chart.support, Joined f g q z := by
  let a := GluingChart.imageIso (X := spaces smoothModel) (i := A.region.index) (k := q.ambient)
    q.chart.left q.chart.first A.region.compact q.fl q.il
  let b := GluingChart.imageIso (X := spaces smoothModel) (i := B.region.index) (k := q.ambient)
    q.chart.right q.chart.second B.region.compact q.fr q.ir
  have l := image_mono (f := q.chart.left) (Region.image_subset f.val)
  have r := q.chart.gluingSubset_image.subset.trans (image_mono (Region.image_subset g.val))
  refine transport_glue f g l r (q.chart.intersection (Region.image_subset f.val)
    (Region.image_subset g.val)) a b (gluingSubsetIso f g hf q) ?_ ?_
  · refine (congrArg (fun z => z ≫ a.hom) (Region.rangeIso_incl f.val hf).symm).trans ?_
    rw [Category.assoc, gluingSubsetIso, Iso.trans_hom, Category.assoc]
    apply congrArg
    apply Region.mk_eq.mpr
    intro x _
    exact EventuallyEq.rfl
  · refine (congrArg (fun z => z ≫ b.hom) (Region.rangeIso_incl g.val hg).symm).trans ?_
    rw [← he, Category.assoc, Category.assoc, gluingSubsetIso, Iso.trans_hom, Category.assoc]
    apply congrArg
    apply Region.mk_eq.mpr
    intro x hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp q.chart.agree x hx] with y hy
    exact congrArg some hy.symm

end Wormholes.Spatial.Germ.Spacetime
