module

public import Wormholes.SourceShortCylinderRegion
public import Wormholes.SourceGermEquivariance

/-!
# Coordinates of an equivariant germ

The two sides of a representative need only be invertible at the
slice. Translation equivariance forces the same spatial bijection on
every time slice in the representative.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep TopologicalSpace Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  {translations : LocalTimeTranslations (sources := sources) N timeCoordinate}
variable {P' : Type u} [TopologicalSpace P'] {N' : sources.XManifold} {c' : N'.base.TimeCoordinate P'}
  {translations' : LocalTimeTranslations (sources := sources) N' c'}
  [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]
  [Nonempty N'.base.space] [T2Space P'] [SecondCountableTopology P']
  {conjugation : sources.Conjugation} {σ : ℝ →+ ℝ}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)


structure Window (translations : LocalTimeTranslations (sources := sources) N timeCoordinate) (translations' :
    LocalTimeTranslations (sources := sources) N' c')
    (conjugation : sources.Conjugation) (σ : ℝ →+ ℝ) (e : germOf translations.zeroSlice ≅
      conjugation.germBar.obj (germOf translations'.zeroSlice)) where
  representative : sources.GermRep
  restriction : representative ⟶ translations.zeroSlice
  toConjugate : representative ⟶ conjugation.barGermRep.obj translations'.zeroSlice
  left : shrink sources restriction
  agrees : (germFunctor).map restriction ≫ e.hom = (germFunctor).map toConjugate
  preserves : (translations.translationRelation.restrict restriction.arrow).Preserves translations'.translationRelation
    conjugation σ toConjugate.arrow

namespace Window
variable {e : (germs sources).obj translations.zeroSlice ≅ conjugation.germBar.obj ((germs sources).obj
  translations'.zeroSlice)}
  (W : Window translations translations' conjugation σ e)


abbrev coord (x : W.representative.ambient.base.space) := timeCoordinate.coord (W.restriction.arrow.base x)
abbrev target (x : W.representative.ambient.base.space) :=
  c'.coord ((W.toConjugate.arrow.base ≫ eqToHom (conjugation.base N')) x)

theorem mem (x : W.representative.ambient.base.space) : x ∈ W.representative.carrier ↔ (W.coord x).1 = 0 := by
  refine ⟨fun hx => W.restriction.valid hx,fun hx => ?_⟩
  obtain ⟨y,hy,h⟩ := W.left.2 (show W.restriction.arrow.base x ∈ translations.zeroSlice.carrier from hx)
  exact W.left.1 h ▸ hy

theorem zero_cover : Cylinder.zero SpatialFactor ⊆ range W.coord := by
  intro x hx
  obtain ⟨y,rfl⟩ := timeCoordinate.cover hx
  obtain ⟨z,_,hz⟩ := W.left.2 (show y ∈ translations.zeroSlice.carrier from hx)
  exact ⟨z,congrArg timeCoordinate.coord hz⟩

theorem zero_bij : BijOn W.target W.representative.carrier (Cylinder.zero P') := by
  let _ := shrink_iso W.restriction W.left
  have h : IsIso ((germFunctor).map W.toConjugate) := by
    rw [← W.agrees]
    exact (asIso ((germFunctor).map W.restriction) ≪≫ e).isIso_hom
  let i := (homeomorph (asIso ((germFunctor).map W.toConjugate))).trans (conjugation.subsetHomeo
    translations'.zeroSlice)
  have hi (x : W.representative.carrier) : c'.coord (i x).val = W.target x.val := by
    change c'.coord (conjugation.baseHomeo translations'.zeroSlice (point ((germFunctor).map W.toConjugate)
      x).val) = _
    rw [point_map_val]
    rfl
  refine ⟨fun x hx => W.toConjugate.valid hx,?_,?_⟩
  · intro x hx y hy hxy
    have eq : i ⟨x,hx⟩ = i ⟨y,hy⟩ :=
      Subtype.ext (c'.embedding.injective ((hi ⟨x,hx⟩).trans (hxy.trans (hi ⟨y,hy⟩).symm)))
    exact congrArg Subtype.val (i.injective eq)
  · intro y hy
    obtain ⟨z,rfl⟩ := c'.cover hy
    obtain ⟨x,hx⟩ := i.surjective (⟨z,hy⟩ : translations'.zeroSlice.carrier)
    exact ⟨x.val,x.property,(hi x).symm.trans (congrArg (fun w : translations'.zeroSlice.carrier =>
      c'.coord w.val) hx)⟩

theorem spatial : ∃ f : SpatialFactor ≃ P', ∀ x, W.target x = (σ (W.coord x).1, f (W.coord x).2) := by
  let i := W.restriction.arrow.base ≫ timeCoordinate.incl translations.smooth
  let j := W.toConjugate.arrow.base ≫ eqToHom (conjugation.base N') ≫ c'.incl translations'.smooth
  have hi : Function.Injective i.toFun := timeCoordinate.embedding.injective.comp W.left.1
  have hj : BijOn j.toFun (((timeCoordinate.chart translations.smooth).coordinates ∘ i.toFun) ⁻¹' Cylinder.zero
    SpatialFactor)
      ((c'.chart translations'.smooth).coordinates ⁻¹' Cylinder.zero P') := by
    have h : ((timeCoordinate.chart translations.smooth).coordinates ∘ i.toFun) ⁻¹' Cylinder.zero
      SpatialFactor = W.representative.carrier :=
      Set.ext fun x => (W.mem x).symm
    rw [h]
    exact W.zero_bij
  obtain ⟨f,hf,he⟩ := (timeCoordinate.chart translations.smooth).spatial (c'.chart translations'.smooth) i
    j σ W.zero_cover hj
    ((translations.translationRelation.restrict W.restriction.arrow).equivariantOn translations'.translationRelation
      conjugation σ W.toConjugate.arrow hi W.preserves)
  exact ⟨Equiv.ofBijective f hf,he⟩

def spatialEquiv : SpatialFactor ≃ P' := W.spatial.choose

theorem coordinates (x : W.representative.ambient.base.space) :
    W.target x = (σ (W.coord x).1, W.spatialEquiv (W.coord x).2) := W.spatial.choose_spec x

end Window
end LocalTimeTranslations
end Wormholes.Source.SmoothStack
