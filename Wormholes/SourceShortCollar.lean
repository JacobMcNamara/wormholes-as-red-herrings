module

public import Wormholes.SourceShortBand
public import Wormholes.SourceGermCutRegion
public import Wormholes.SourceGermCutChart

/-!
# A collar in a local time chart

The spatial factor is the given connected slice. The chart need only
contain its zero section. We use the open images of the embedding
representative and the time coordinate on their common domain.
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
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
variable {K L R : Set N.base.space} {s t : ℝ}


open Filter Topology
open scoped Topology
variable {translations} {X : sources.GermRep} {U V : Set X.ambient.base.space}

variable (p : Chart N translations.zeroSlice.carrier X) (hi : Function.Injective p.app.base.toFun)

def chartCoord (x : p.dom) := timeCoordinate.coord x.val

theorem open_chartCoord : IsOpenEmbedding (chartCoord p) :=
  timeCoordinate.embedding.comp p.dom.isOpen.isOpenEmbedding_subtypeVal

section
variable [Nonempty SpatialFactor] [Nonempty X.ambient.base.space]

def collar : OpenPartialHomeomorph (ℝ × SpatialFactor) X.ambient.base.space :=
  Chart.betweenImages (open_chartCoord p)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap p.app.base.continuous hi
      p.app.base.etale.isOpenMap)

theorem collar_apply (x : p.dom) : collar p hi (chartCoord p x) = p.app.base x :=
  (open_chartCoord p).injective.extend_apply p.app.base.toFun Classical.ofNonempty x

theorem collar_image {D : Set ℝ} (h : D ×ˢ (univ : Set SpatialFactor) ⊆ (collar p hi).source) :
    collar p hi '' (D ×ˢ univ) = p.imageSet (translations.sectionAt D).carrier := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,rfl⟩ := (show z ∈ range (chartCoord p) from h hz)
    exact ⟨x,hz.1,(collar_apply p hi x).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨chartCoord p x,⟨hx,mem_univ _⟩,collar_apply p hi x⟩

theorem collar_covers (b : SpatialFactor) : (0,b) ∈ (collar p hi).source := by
  obtain ⟨x,hx⟩ := timeCoordinate.cover (show (0,b) ∈ Cylinder.zero SpatialFactor from rfl)
  have hz := congrArg Prod.fst hx
  exact ⟨⟨x,p.covers hz⟩,hx⟩

theorem collar_zero : collar p hi '' ({0} ×ˢ univ) = spatialImage p.germ := by
  rw [p.spatialImage_germ]
  apply collar_image p hi
  rintro ⟨s,b⟩ hs
  have e : s = 0 := hs.1
  subst s
  exact collar_covers p hi b

theorem collar_side
    (ho : OmitsSide p.germ (timeCoordinate.coord ⁻¹' (Cylinder.sides SpatialFactor).future))
      (b : SpatialFactor) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),b), collar p hi z ∈ X.carrier ↔ z.1 ≤ 0 := by
  obtain ⟨x,hx⟩ := (show (0,b) ∈ range (chartCoord p) from collar_covers p hi b)
  have hz : x.val ∈ translations.zeroSlice.carrier := congrArg Prod.fst hx
  have he : ∀ᶠ w in 𝓝 x, p.app.base w ∈ X.carrier ↔ ¬ 0 < (chartCoord p w).1 :=
    ho.on_rep _ (translations.zeroSlice.incl_shrink p.dom p.covers) p.leg p.incl_germ x hz
  rw [← hx,← (open_chartCoord p).map_nhds_eq x,eventually_map]
  filter_upwards [he] with w hw
  rw [collar_apply]
  exact hw.trans not_lt

theorem collar_inside {D : Set ℝ} (h : D ×ˢ (univ : Set SpatialFactor) ⊆ (collar p hi).source) :
    (translations.sectionAt D).carrier ⊆ p.dom := by
  intro x hx
  obtain ⟨y,hy⟩ := (show timeCoordinate.coord x ∈ range (chartCoord p) from h ⟨hx,mem_univ _⟩)
  exact timeCoordinate.embedding.injective (show timeCoordinate.coord y.val =
    timeCoordinate.coord x from hy) ▸ y.property

end
end LocalTimeTranslations
end Wormholes.Source.SmoothStack
