module

public import Wormholes.SourceRestrictAction

/-!
# Shrinking the time collar

A partial action given for arbitrarily small positive and negative
times on a single neighborhood determines the chart needed for the
geometric construction. The comparison with the given steps is an
equality of 𝓧-preserving local diffeomorphisms over the actual spatial neighborhood.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory CategoryTheory.Limits TopologicalSpace Wormholes.Spatial.Germ GermRep

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {boundaryModel : Set ModelSpace} {s : Slice sources boundaryModel}

namespace GermRep.Slice.TimeCollar

variable (c : TimeCollar s) {ε : ℝ}

def band (ε : ℝ) : Opens s.germRep.ambient.base.space :=
  ⟨Subtype.val '' {x : c.domain | |(c.coord x).1| < ε / 2},
    c.domain.isOpen.isOpenMap_subtype_val _ (isOpen_lt
      c.embedding.continuous.fst.abs continuous_const)⟩

theorem band_le (ε : ℝ) : c.band ε ≤ c.domain := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

def thin (h : 0 < ε) : TimeCollar s where
  domain := c.band ε
  contains := by
    intro x hx
    refine ⟨⟨x,c.contains hx⟩,?_,rfl⟩
    change |(c.coord _).1| < ε / 2
    rw [c.center ⟨x,hx⟩]
    simpa using half_pos h
  coord := c.coord ∘ Set.inclusion (SetLike.coe_subset_coe.mpr (c.band_le ε))
  embedding := c.embedding.comp (Opens.isOpenEmbedding_of_le (c.band_le ε))
  center := c.center
  future x := c.future ⟨x.val,c.band_le ε x.property⟩
  past x := c.past ⟨x.val,c.band_le ε x.property⟩

theorem narrow (h : 0 < ε) :
    ShortTimeTranslations.Narrow (N := (c.thin h).source) (c.thin h).patch ε := by
  intro x
  obtain ⟨x,y⟩ := x
  obtain ⟨a,ha,rfl⟩ := y
  exact ha

def includeBand (h : 0 < ε) : (c.thin h).source ⟶ c.source :=
  withinOpen _ (c.band_le ε)

theorem includeBand_coords (h : 0 < ε) (x : (c.thin h).source.base.space) :
    c.patch.coord ((c.includeBand h).base x) = (c.thin h).patch.coord x := by
  erw [includeBand,withinOpen_base]
  rfl

theorem includeBand_inj (h : 0 < ε) : Function.Injective (c.includeBand h).base.toFun := by
  erw [includeBand,withinOpen_base]
  exact fun _ _ e => Subtype.ext (congrArg (fun x : c.domain => x.val) e)

variable (h : 0 < ε) (d : ShortTimeTranslations (sources := sources) c.source c.patch ε)

/-- Restrict the time translations to a germ of spacetime along the same slice. -/
def withTranslations (h : 0 < ε) (d : ShortTimeTranslations (sources := sources) c.source c.patch ε) :
    s.TranslationCollar where
  toTimeCollar := c.thin h
  action := (d.restrict (c.includeBand h) (c.includeBand_inj h)
    (c.includeBand_coords h)).extend (c.narrow h)

/-- On the thin patch and at every small time the action is the restriction
of the prescribed translation, including the identification of 𝓧-structures. -/
theorem withTranslations_translateOnOverlap (t : ℝ) (ht : |t| < ε) :
    (c.withTranslations h d).action.translateOnOverlap t ≫ c.includeBand h =
      ShortTimeTranslations.leg (c.includeBand h) (c.includeBand_coords h) t ≫ d.translateOnOverlap t ht := by
  let r := d.restrict (c.includeBand h) (c.includeBand_inj h) (c.includeBand_coords h)
  change r.extendTranslation (c.narrow h) t ≫ c.includeBand h = _
  rw [r.extendTranslation_eq (c.narrow h) t ht]
  exact d.restrictTranslation_spec _ (c.includeBand_inj h) (c.includeBand_coords h) t ht

end GermRep.Slice.TimeCollar
end Wormholes.Source.SmoothStack
