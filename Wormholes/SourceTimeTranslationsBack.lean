module

public import Wormholes.SourceTimeTranslationsSides

/-!
# Translating a cylinder to the interval [−t, 0]

Translation by −t sends the initial slice to the cut and the final
slice to the original outgoing boundary identification.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

open Set Filter
open scoped Topology
universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace TimeTranslationsOnProduct
variable (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

abbrev band (t : ℝ) : sources.GermRep := onSet translations.ambient (translations.coordinates ⁻¹' (Icc
    (-t) 0 ×ˢ univ))
abbrev cutSlice (t : ℝ) : sources.GermRep := onSet translations.ambient (translations.coordinates ⁻¹'
    ({-t} ×ˢ univ))

theorem cut_sub (ht : 0 < t) : (translations.cutSlice t).carrier ⊆ (translations.band t).carrier := by
  intro x hx
  have he : (translations.coordinates x).1 = -t := hx.1
  exact ⟨⟨he.ge,he.le.trans (neg_nonpos.mpr ht.le)⟩,mem_univ _⟩

theorem zeroSlice_sub (ht : 0 < t) : translations.zeroSlice.carrier ⊆ (translations.band t).carrier := by
  intro x hx
  have he : (translations.coordinates x).1 = 0 := hx
  exact ⟨⟨(neg_nonpos.mpr ht.le).trans he.ge,he.le⟩,mem_univ _⟩

def reverseCylinderInclusion (t : ℝ) : translations.cylinderRegion t ⟶ translations.band t where
  arrow := translations.timeTranslation (-t)
  valid := by
    intro x hx
    change (translations.coordinates x).1 ∈ Icc 0 t at hx
    change translations.coordinates ((translations.timeTranslation (-t)).base x) ∈ Icc (-t) 0 ×ˢ univ
    rw [translations.coord]
    exact ⟨⟨le_add_of_nonneg_right hx.1,(add_le_add_right hx.2 (-t)).trans_eq (neg_add_cancel _)⟩,mem_univ _⟩

def backFace (t : ℝ) : translations.zeroSlice ⟶ translations.cutSlice t where
  arrow := translations.timeTranslation (-t)
  valid := by
    intro x hx
    change translations.coordinates ((translations.timeTranslation (-t)).base x) ∈ {-t} ×ˢ univ
    rw [translations.coord,show (translations.coordinates x).1 = 0 from hx,add_zero]
    exact ⟨rfl,mem_univ _⟩

theorem timeTranslation_back (t : ℝ) (x : translations.ambient.base.space) :
    (translations.timeTranslation (-t)).base ((translations.timeTranslation t).base x) = x := by
  apply translations.coordinates.injective
  rw [translations.coord,translations.coord]
  simp

theorem reverseCylinderInclusion_shrink (t : ℝ) : shrink sources (translations.reverseCylinderInclusion t) := by
  refine ⟨translations.timeTranslation_injective _,fun x hx => ⟨(translations.timeTranslation t).base
    x,?_,translations.timeTranslation_back t x⟩⟩
  change (translations.coordinates ((translations.timeTranslation t).base x)).1 ∈ Icc 0 t
  have he : (translations.coordinates x).1 ∈ Icc (-t) 0 := hx.1
  rw [translations.coord]
  exact ⟨neg_le_iff_add_nonneg'.mp he.1,add_le_of_nonpos_right he.2⟩

theorem backFace_shrink (t : ℝ) : shrink sources (translations.backFace t) := by
  refine ⟨translations.timeTranslation_injective _,fun x hx => ⟨(translations.timeTranslation t).base
    x,?_,translations.timeTranslation_back t x⟩⟩
  change (translations.coordinates ((translations.timeTranslation t).base x)).1 = 0
  rw [translations.coord,show (translations.coordinates x).1 = -t from hx.1,add_neg_cancel]

def back (t : ℝ) : germOf (translations.cylinderRegion t) ≅ germOf (translations.band t) :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (translations.reverseCylinderInclusion_shrink t)

def earlier (t : ℝ) : germOf translations.zeroSlice ≅ germOf (translations.cutSlice t) :=
  Localization.isoOfHom (germs sources) (shrink sources) _ (translations.backFace_shrink t)

theorem start_back (ht : 0 < t) :
    translations.start ht ≫ (translations.back t).hom = (translations.earlier t).hom ≫ sub translations.ambient
      (translations.cut_sub ht) := by
  change (germFunctor).map _ ≫ (germFunctor).map (translations.reverseCylinderInclusion t) =
    (germFunctor).map (translations.backFace t) ≫ (germFunctor).map _
  rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  exact congrArg (germs sources).map
    (hom_ext ((Category.id_comp (translations.timeTranslation (-t))).trans (Category.comp_id _).symm))

theorem finish_back (ht : 0 < t) :
    translations.finish ht ≫ (translations.back t).hom = sub translations.ambient (translations.zeroSlice_sub
      ht) := by
  change (germFunctor).map _ ≫ (germFunctor).map (translations.reverseCylinderInclusion t) = (germFunctor).map _
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg (germs sources).map (hom_ext ((translations.comp t (-t)).trans
    (by rw [neg_add_cancel,translations.zero]; rfl)))

theorem earlier_future (t : ℝ) :
    CarriesSide (translations.earlier t).hom (translations.coordinates ⁻¹' (Cylinder.sides SpatialFactor).future)
      {x | -t < (translations.coordinates x).1} := by
  refine ⟨translations.zeroSlice,𝟙 _,(shrink sources).id_mem _,translations.backFace t,?_,?_⟩
  · rw [CategoryTheory.Functor.map_id,Category.id_comp]
    rfl
  · intro x
    change -t < (translations.coordinates ((translations.timeTranslation (-t)).base x)).1 ↔
      0 < (translations.coordinates x).1
    simp [translations.coord]

end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep
