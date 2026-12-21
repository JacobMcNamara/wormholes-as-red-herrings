module

public import Wormholes.SourceTimeAction
public import Wormholes.SourceGermSlice

/-!
# A representative of the germ with a local time coordinate

Near a connected spatial manifold B choose coordinates (τ,x) centered
at (0,x) on B. The regions τ < 0 and τ > 0 are the past and future
for the chosen arrow of time. The chart need only be an open embedding
with image containing {0} × B. `identifyZeroSlice` identifies the original
germ of spacetime with the one in this neighborhood.

`TranslationCollar` adds local translations preserving the 𝓧-structure.
It is how Lean represents the symmetry of §3.2.1. For a metric
as in (3.21) the lapse N_B(x) can depend on x. The time parameter
need not measure a common proper distance along every orbit.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice

open CategoryTheory TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {boundaryModel : Set ModelSpace}
    {s : Slice sources boundaryModel}

structure TimeCollar (s : Slice sources boundaryModel) where
  domain : Opens s.germRep.ambient.base.space
  contains : s.germRep.carrier ⊆ domain
  coord : domain → ℝ × s.germRep.carrier
  embedding : Topology.IsOpenEmbedding coord
  center : ∀ x : s.germRep.carrier, coord ⟨x.val, contains x.property⟩ = (0,x)
  future : ∀ x : domain, x.val ∈ s.sides.future ↔ 0 < (coord x).1
  past : ∀ x : domain, x.val ∈ s.sides.past ↔ (coord x).1 < 0

namespace TimeCollar

variable (c : TimeCollar s)

abbrev source : sources.XManifold := part s.germRep.ambient c.domain

def patch : c.source.base.TimeCoordinate s.germRep.carrier where
  coord := c.coord
  embedding := c.embedding
  cover := by
    rintro ⟨t,x⟩ (ht : t = 0)
    exact ⟨_,(c.center x).trans (by rw [ht])⟩

instance nonempty : Nonempty c.source.base.space := by
  obtain ⟨x,hx⟩ := s.connected.nonempty
  exact ⟨⟨x,c.contains hx⟩⟩

abbrev zeroSlice : sources.GermRep := onSet c.source (c.coord ⁻¹' Cylinder.zero s.germRep.carrier)

theorem mem_zeroSlice (x : c.domain) : x ∈ c.zeroSlice.carrier ↔ x.val ∈ s.germRep.carrier := by
  constructor
  · intro hx
    let y := (c.coord x).2
    have he : c.coord x = (0,y) := Prod.ext hx rfl
    have e := c.embedding.injective (he.trans (c.center y).symm)
    rw [e]
    exact y.property
  · intro hx
    exact congrArg Prod.fst (c.center ⟨x.val,hx⟩)

def inclusion : c.zeroSlice ⟶ s.germRep :=
  ⟨enter s.germRep.ambient c.domain, fun x => (c.mem_zeroSlice x).mp⟩

theorem shrink_inclusion : shrink sources c.inclusion := by
  refine ⟨Subtype.val_injective,?_⟩
  intro x hx
  exact ⟨⟨x,c.contains hx⟩,(c.mem_zeroSlice _).mpr hx,rfl⟩

/-- Identify the germ of spacetime along B with the germ along
the slice at time zero. This is inverse to the inclusion. -/
def identifyZeroSlice : (germs sources).obj s.germRep ≅ (germs sources).obj c.zeroSlice :=
  (Localization.isoOfHom (germs sources) (shrink sources) _ c.shrink_inclusion).symm

theorem identifyZeroSlice_future : CarriesSide c.identifyZeroSlice.hom s.sides.future
    (c.coord ⁻¹' (Cylinder.sides s.germRep.carrier).future) :=
  ⟨_,c.inclusion,c.shrink_inclusion,𝟙 _,by
    change c.identifyZeroSlice.inv ≫ c.identifyZeroSlice.hom = _
    rw [c.identifyZeroSlice.inv_hom_id,(germs sources).map_id],fun x => (c.future x).symm⟩

theorem identifyZeroSlice_past : CarriesSide c.identifyZeroSlice.hom s.sides.past
    (c.coord ⁻¹' (Cylinder.sides s.germRep.carrier).past) :=
  ⟨_,c.inclusion,c.shrink_inclusion,𝟙 _,by
    change c.identifyZeroSlice.inv ≫ c.identifyZeroSlice.hom = _
    rw [c.identifyZeroSlice.inv_hom_id,(germs sources).map_id],fun x => (c.past x).symm⟩

abbrev Action := LocalTimeTranslations (sources := sources) c.source c.patch

end TimeCollar

/-- A time chart together with 𝓧-preserving local translations.
The chart and the identification at time zero specify the representative. -/
structure TranslationCollar (s : Slice sources boundaryModel) extends TimeCollar s where
  action : toTimeCollar.Action

end Wormholes.Source.SmoothStack.GermRep.Slice
