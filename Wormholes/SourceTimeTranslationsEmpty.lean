module

public import Wormholes.SourceTimeTranslationsPair
public import Wormholes.SourceGermFamilyBase

/-!
# Time translations on the empty spatial manifold

The empty 𝓧-manifold is initial by descent. Its time-slice at time zero is initial
in the germ category and every boundary identification of that slice omits either side.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct

open CategoryTheory

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (sources : SmoothStack.{u,v,h,v',u'} smoothModel)

def emptyTranslations : TimeTranslationsOnProduct sources PEmpty.{b+1} where
  ambient := emptyTotal sources.value
  coordinates := by
    letI : IsEmpty (emptyTotal sources.value).base.space := inferInstanceAs (IsEmpty (ULift.{u} Empty))
    exact Homeomorph.empty
  timeTranslation _ := 𝟙 _
  coord _ x := (show ULift.{u} Empty from x).down.elim
  zero := rfl
  comp _ _ := Category.id_comp _

theorem emptyTranslations_isEmpty : IsEmpty (emptyTranslations.{u,v,h,v',u',b} sources).ambient.base.space :=
  inferInstanceAs (IsEmpty (ULift.{u} Empty))

def emptyTranslations_initial : Limits.IsInitial (emptyTranslations.{u,v,h,v',u',b} sources).ambient :=
  emptyTotalInitial sources.value

def emptySlice_initial : Limits.IsInitial ((germs sources).obj (emptyTranslations.{u,v,h,v',u',b}
    sources).zeroSlice) := by
  let _ := emptyTranslations_isEmpty.{u,v,h,v',u',b} sources
  apply empty_initial
  ext x
  exact isEmptyElim x

theorem emptySlice_omits {T : sources.GermRep}
    (f : (germs sources).obj (emptyTranslations.{u,v,h,v',u',b} sources).zeroSlice ⟶ (germs sources).obj T)
    (s : Set (emptyTranslations.{u,v,h,v',u',b} sources).ambient.base.space) : OmitsSide f s := by
  let _ := emptyTranslations_isEmpty.{u,v,h,v',u',b} sources
  obtain ⟨D,r,hr,p,hp⟩ := representative f
  exact OmitsSide.of_eventually r hr p hp fun z _ => isEmptyElim (r.arrow.base z)

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct
