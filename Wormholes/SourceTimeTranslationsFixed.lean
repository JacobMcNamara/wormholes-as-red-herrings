module

public import Wormholes.SourceTimeTranslationsReflect
public import Wormholes.SourceGermBarPoints

/-!
# The reflected zero germ fixes the spatial slice pointwise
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

open Set Filter
open scoped Topology
universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace TimeTranslationsOnProduct
variable (translations : TimeTranslationsOnProduct sources SpatialFactor) {s t : ℝ}

variable {translations} {conjugation : sources.Conjugation} (j : translations.Reflect conjugation)

theorem Reflect.fixes (x : translations.zeroSlice.carrier) :
    conjugation.subsetHomeo translations.zeroSlice (point (Y :=
      conjugation.barGermRep.obj translations.zeroSlice) j.zeroSlice.hom x) = x := by
  apply Subtype.ext
  rw [conjugation.subsetHomeo_val]
  change conjugation.baseHomeo translations.zeroSlice (point ((germFunctor).map j.zeroSliceIso.hom) x).val =
    x.val
  rw [point_map_val]
  apply translations.coordinates.injective
  change translations.coordinates ((eqToHom (conjugation.base translations.ambient)).toFun
    (j.reflection.hom.base x.val)) = translations.coordinates x.val
  rw [j.coord]
  apply Prod.ext
  · change -(translations.coordinates x.val).1 = (translations.coordinates x.val).1
    rw [show (translations.coordinates x.val).1 = 0 from x.property,neg_zero]
  · rfl

end TimeTranslationsOnProduct

end Wormholes.Source.SmoothStack.GermRep
