module

public import Wormholes.SourceSliceTimeCollar
public import Wormholes.SourceSymmetryAtZero
public import Wormholes.SpatialBoundaryInduction

/-!
# A product with time translations for one connected spatial manifold

Here the disjoint union of the family with one member is B itself.
The identification with the slice at time zero uses the inverse of
the inclusion of a neighborhood after passing to germs of spacetime.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial Germ Bordism

universe u v h v' u' z k w
section
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {boundaryModel : Set ModelSpace}

local notation "germOf" => Functor.obj (germs sources)

def BoundaryUnion.singleton (s : CoorientedGermRep sources) : BoundaryUnion (fun _ : PUnit.{w+1} => s) where
  apex := s
  leg _ := 𝟙 _
  cover x := ⟨PUnit.unit, x, point_id x⟩
  universal f := by
    refine ⟨f PUnit.unit,?_,fun m h => (Category.id_comp m).symm.trans (h PUnit.unit)⟩
    rintro ⟨⟩
    exact Category.id_comp _
  future f := by simp only [Category.id_comp, forall_const]
  past f := by simp only [Category.id_comp, forall_const]

namespace Slice.TranslationCollar

variable {s t : Slice sources boundaryModel} (d : s.TranslationCollar) (d' : t.TranslationCollar)

abbrev translations := d.action.translationRelation

/-- The induced germ comparison in the two chosen coordinate neighborhoods. -/
def inCharts (conjugation : sources.Conjugation) (e : germOf s.germRep ≅ conjugation.germBar.obj
    (germOf t.germRep)) :
    germOf d.zeroSlice ≅ conjugation.germBar.obj (germOf d'.zeroSlice) :=
  d.identifyZeroSlice.symm ≪≫ e ≪≫ conjugation.germBar.mapIso d'.identifyZeroSlice

theorem identifyZeroSlice_inCharts (conjugation : sources.Conjugation)
    (e : germOf s.germRep ≅ conjugation.germBar.obj (germOf t.germRep)) :
    d.identifyZeroSlice.hom ≫ (d.inCharts d' conjugation e).hom = e.hom ≫
      conjugation.germBar.map d'.identifyZeroSlice.hom :=
  d.identifyZeroSlice.hom_inv_id_assoc _

def Equivariant (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ)
    (e : germOf s.germRep ≅ conjugation.germBar.obj (germOf t.germRep)) : Prop :=
  d.translations.EquivariantGerm d'.translations conjugation σ (S := d.zeroSlice.carrier)
    (T := d'.zeroSlice.carrier)
    (d.inCharts d' conjugation e).hom

end Slice.TranslationCollar

end

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {boundaryModel : Set ModelSpace}


namespace Bordism

variable {Component : Type z} [Groupoid.{k} Component] (sliceFunctor : Component ⥤ Slice sources boundaryModel)
  (X : Component)
  (d : (sliceFunctor.obj X).TranslationCollar)

def cylinderModelOfCollar :
    LocalCylinderModel sliceFunctor (Boundary.singleton.{w} X) (sliceFunctor.obj X).germRep.carrier where
  modelSpacetime := d.patch.total d.action.smooth
  timeCoordinate := d.patch.chart d.action.smooth
  ambient := d.source
  modelInclusion := d.patch.incl d.action.smooth
  hi := d.embedding.injective
  cover := d.patch.cover
  translationRelation := d.translations
  boundaryUnion := BoundaryUnion.singleton (sliceFunctor.obj X).toCoorientedGermRep
  zeroSliceIdentification := d.identifyZeroSlice
  future := d.identifyZeroSlice_future
  past := d.identifyZeroSlice_past

theorem cylinderModelOfCollar_origin (i : (Boundary.singleton.{w} X).Index) :
    (cylinderModelOfCollar sliceFunctor X d).origin i = d.identifyZeroSlice.hom := Category.id_comp _

theorem cylinderModelOfCollar_extend_origin (i : (Boundary.singleton.{w} X).Index) :
    (cylinderModelOfCollar sliceFunctor X d).extend.origin i =
      d.identifyZeroSlice.hom ≫ (cylinderModelOfCollar.{u,v,h,v',u',z,k,w} sliceFunctor X d).zeroSliceIso.hom :=
  Category.id_comp _

end Bordism
end Wormholes.Source.SmoothStack.GermRep
