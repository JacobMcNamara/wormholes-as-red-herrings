module

public import Wormholes.SourceTimeTranslationsInclusion
public import Wormholes.SourceTimeTranslationsSides

/-!
# Finite disjoint decompositions of products with time translations

A decomposition remembers the full embeddings into the ambient 𝓧-manifold
and the corresponding maps of germs. Existence will follow by finite
induction, using the binary coproduct from stack descent.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

open Set
universe b w
local notation "germOf" => Functor.obj (germs sources)

structure CompactTimeTranslations (sources : SmoothStack.{u,v,h,v',u'} smoothModel) where
  SpatialFactor : Type b
  [top : TopologicalSpace SpatialFactor]
  [compact : CompactSpace SpatialFactor]
  translations : TimeTranslationsOnProduct sources SpatialFactor

attribute [instance] CompactTimeTranslations.top CompactTimeTranslations.compact

variable {ι : Type w}

structure Components (D : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources) (compactTranslations :
    CompactTimeTranslations.{u,v,h,v',u',b} sources) where
  leg : ∀ i, (D i).translations.Inclusion compactTranslations.translations
  cover : ∀ z, ∃ i x, (leg i).app.base x = z
  separate : ∀ {i j} (x : (D i).translations.ambient.base.space) (y : (D j).translations.ambient.base.space),
    (leg i).app.base x = (leg j).app.base y → i = j
  universal : ∀ {Y : sources.XManifold} (f : ∀ i, (D i).translations.ambient ⟶ Y),
    ∃! m : compactTranslations.translations.ambient ⟶ Y, ∀ i, (leg i).app ≫ m = f i
  zeroSlice_universal : ∀ {Y : (shrink sources).Localization} (f : ∀ i, germOf (D i).translations.zeroSlice ⟶ Y),
    ∃! m : germOf compactTranslations.translations.zeroSlice ⟶ Y, ∀ i, (leg i).zeroSlice ≫ m = f i
  future : ∀ {Y : sources.GermRep} (f : germOf compactTranslations.translations.zeroSlice ⟶ germOf Y),
    OmitsSide f (compactTranslations.translations.coordinates ⁻¹' (Cylinder.sides compactTranslations.SpatialFactor).future) ↔
    ∀ i, OmitsSide ((leg i).zeroSlice ≫ f) ((D i).translations.coordinates ⁻¹' (Cylinder.sides
      (D i).SpatialFactor).future)
  past : ∀ {Y : sources.GermRep} (f : germOf compactTranslations.translations.zeroSlice ⟶ germOf Y),
    OmitsSide f (compactTranslations.translations.coordinates ⁻¹' (Cylinder.sides compactTranslations.SpatialFactor).past) ↔
    ∀ i, OmitsSide ((leg i).zeroSlice ≫ f) ((D i).translations.coordinates ⁻¹' (Cylinder.sides
      (D i).SpatialFactor).past)

namespace Components
variable {D : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources} {compactTranslations :
  CompactTimeTranslations.{u,v,h,v',u',b} sources}
  (q : Components D compactTranslations) {Y : sources.XManifold}

theorem ext {f g : compactTranslations.translations.ambient ⟶ Y} (h : ∀ i, (q.leg i).app ≫ f = (q.leg i).app ≫ g) :
    f = g := (q.universal (fun i => (q.leg i).app ≫ g)).unique h (fun _ => rfl)

def desc (f : ∀ i, (D i).translations.ambient ⟶ Y) : compactTranslations.translations.ambient ⟶ Y :=
    (q.universal f).choose

@[reassoc] theorem leg_desc (f : ∀ i, (D i).translations.ambient ⟶ Y) (i : ι) :
    (q.leg i).app ≫ q.desc f = f i := (q.universal f).choose_spec.1 i

theorem zeroSlice_cover (x : compactTranslations.translations.zeroSlice.carrier) :
    ∃ i y, point (q.leg i).zeroSlice y = x := by
  obtain ⟨i,y,e⟩ := q.cover x.val
  have h : y ∈ (D i).translations.zeroSlice.carrier := ((q.leg i).zeroSlice_iff y).mp (e.symm ▸ x.property)
  exact ⟨i,⟨y,h⟩,Subtype.ext (((q.leg i).point_zeroSlice _).trans e)⟩

end Components

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
