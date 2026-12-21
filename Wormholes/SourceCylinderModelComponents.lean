module

public import Wormholes.SourceTimeTranslationsComponentsPair
public import Wormholes.SourceTimeTranslationsFinite
public import Wormholes.SourceZeroSliceFamily
public import Wormholes.SourceCylinderModelCompare
public import Wormholes.SourceCylinderModelPair
public import Wormholes.SourceCylinderModelSingle

/-!
# Time translations on a finite disjoint union

Choose a product with time translations on each connected spatial
manifold. Their disjoint union gives the cylinder for the entire
spatial manifold, including the empty one. Comparing the identifications
at time zero component by component proves compatibility with disjoint
union and independence of the chosen coproduct.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward Outward.ComponentMaps
    TimeTranslationsOnProduct

universe u v h v' u' z k w b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}

/-- A product with time translations for each connected spatial manifold. -/
structure ConnectedCylinderModels (sliceFunctor : Component ⥤ Slice sources boundaryModel) where
  space : Component → Type b
  [top : ∀ X, TopologicalSpace (space X)]
  [compact : ∀ X, CompactSpace (space X)]
  model : ∀ X, CylinderModel sliceFunctor (Boundary.singleton.{w} X) (space X)

attribute [instance] ConnectedCylinderModels.top ConnectedCylinderModels.compact

namespace ConnectedCylinderModels

variable (S : ConnectedCylinderModels.{u,v,h,v',u',z,k,w,b} sliceFunctor)
  {B D : Boundary.{w} Component} {translations₁ translations₂ translations₃ :
    CompactTimeTranslations.{u,v,h,v',u',b} sources}

def family (B : Boundary.{w} Component) (i : B.Index) : CompactTimeTranslations.{u,v,h,v',u',b} sources where
  SpatialFactor := S.space (B.piece i)
  translations := (S.model (B.piece i)).translations

variable (q : Components (S.family B) translations₁)

/-- The slice at time zero is the union of the cooriented components. -/
def cylinderModel : CylinderModel sliceFunctor B translations₁.SpatialFactor where
  translations := translations₁.translations
  boundaryUnion := q.boundaryUnion (boundaryComponents sliceFunctor B) (fun i => (S.model (B.piece i)).single)
    (fun i => (S.model (B.piece i)).single_future)
    (fun i => (S.model (B.piece i)).single_past)
  zeroSliceIdentification := Iso.refl _
  future := CarriesSide.id _
  past := CarriesSide.id _

theorem origin (i : B.Index) :
    (S.cylinderModel q).origin i = (S.model (B.piece i)).single.hom ≫ (q.leg i).zeroSlice :=
  Category.comp_id _

variable (p : Components (S.family D) translations₂) (r : Components (S.family (B.sum D)) translations₃)

/-- The two subfamilies give the two inclusions, even if the chosen
coproduct of the sum was constructed in an unrelated order. -/
def pair : (S.cylinderModel q).translations.Pair (S.cylinderModel p).translations (S.cylinderModel
    r).translations :=
  Components.pair (S.family (B.sum D)) q p r

theorem compatiblePair :
    (S.cylinderModel q).CompatiblePair (S.cylinderModel p) (S.cylinderModel r) (S.pair q p r) := by
  unfold CylinderModel.CompatiblePair
  funext i
  cases i with
  | inl i =>
    change (S.cylinderModel r).origin (.inl i) = (S.cylinderModel q).origin i ≫
      (S.pair q p r).leftInclusion.zeroSlice
    erw [S.origin r, S.origin q]
    symm
    refine (Category.assoc _ (q.leg i).zeroSlice _).trans ?_
    exact congrArg ((S.model (B.piece i)).single.hom ≫ ·)
      (Components.pair_left (S.family (B.sum D)) q p r i)
  | inr i =>
    change (S.cylinderModel r).origin (.inr i) = (S.cylinderModel p).origin i ≫
      (S.pair q p r).rightInclusion.zeroSlice
    erw [S.origin r, S.origin p]
    symm
    refine (Category.assoc _ (p.leg i).zeroSlice _).trans ?_
    exact congrArg ((S.model (D.piece i)).single.hom ≫ ·)
      (Components.pair_right (S.family (B.sum D)) q p r i)

variable (q' : Components (S.family B) translations₂)

/-- The comparison is the map carrying each component to itself. -/
def compare : (S.cylinderModel q).translations.Inclusion (S.cylinderModel q').translations :=
  Components.subfamily (S.family B) id Function.injective_id q q'

theorem compare_origin :
    post (sliceFunctor ⋙ Slice.forget sources boundaryModel) (S.cylinderModel q).origin (S.compare q
      q').zeroSlice =
      (S.cylinderModel q').origin := by
  funext i
  unfold post
  rw [S.origin, S.origin]
  erw [Category.assoc, Components.subfamily_zeroSlice (S.family B) id Function.injective_id q q']
  rfl

theorem compare_isIso : IsIso (S.compare q q').app :=
  (S.cylinderModel q).app_isIso (S.cylinderModel q') _ (S.compare_origin q q')

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

theorem cylinder_eq (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) {t : ℝ} (ht : 0 < t) :
    (S.cylinderModel q).cylinder o ht = (S.cylinderModel q').cylinder o ht :=
  (S.cylinderModel q).cylinder_eq (S.cylinderModel q') _ (S.compare_origin q q') o ht

end ConnectedCylinderModels
end Wormholes.Source.SmoothStack.GermRep.Bordism
