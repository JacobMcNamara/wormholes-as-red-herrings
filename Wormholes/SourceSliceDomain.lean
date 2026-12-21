module

public import Wormholes.SourceGermSliceBar
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Admissible spatial 𝓧-manifolds before choosing ρ

Choose which connected spatial 𝓧-manifolds to admit, with stability
under conjugation and reversal of the arrow of time. The morphisms
are all spatial 𝓧-isomorphisms, preserving the arrow of time.
No choice of time chart restricts the morphisms.

After specifying Hermitian structures, a unitary isomorphism
must preserve them. Any spatial 𝓧-isomorphism becomes unitary if
we equip its target with the transported Hermitian structure.
See `SourceHermitianDomain`.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice

open CategoryTheory
universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {conjugation : sources.Conjugation}
    {boundaryModel : Set ModelSpace}

/-- A collection of connected slices closed under conjugation and reversal of the arrow of time. -/
structure Domain (conjugation : sources.Conjugation) (boundaryModel : Set ModelSpace) where
  allowed : ObjectProperty (Slice sources boundaryModel)
  bar_mem : ∀ {s}, allowed s → allowed (conjugation.barSlice s)
  reverseArrowOfTime_mem : ∀ {s}, allowed s → allowed s.reverse

namespace Domain
variable (D : Domain conjugation boundaryModel)

/-- An admitted connected spatial 𝓧-manifold, with its full
groupoid of spatial 𝓧-isomorphisms. -/
abbrev AdmissibleSlice := D.allowed.FullSubcategory

instance admissibleSliceGroupoid : Groupoid D.AdmissibleSlice :=
  Groupoid.ofFullyFaithfulToGroupoid _ D.allowed.fullyFaithfulι

abbrev inclusion : D.AdmissibleSlice ⥤ Slice sources boundaryModel := D.allowed.ι

def bar : D.AdmissibleSlice ⥤ D.AdmissibleSlice :=
  D.allowed.lift (D.inclusion ⋙ conjugation.sliceBar boundaryModel) (fun X => D.bar_mem X.property)

def reverseArrowOfTime : D.AdmissibleSlice ⥤ D.AdmissibleSlice :=
  D.allowed.lift (D.inclusion ⋙ Slice.reverseArrowOfTime sources boundaryModel) (fun X =>
    D.reverseArrowOfTime_mem X.property)

theorem bar_inclusion : D.bar ⋙ D.inclusion = D.inclusion ⋙ conjugation.sliceBar boundaryModel := rfl

theorem reverseArrowOfTime_inclusion : D.reverseArrowOfTime ⋙ D.inclusion =
    D.inclusion ⋙ Slice.reverseArrowOfTime sources boundaryModel := rfl

theorem reverseArrowOfTime_sq : D.reverseArrowOfTime ⋙ D.reverseArrowOfTime = 𝟭 D.AdmissibleSlice := rfl

theorem comm : D.bar ⋙ D.reverseArrowOfTime = D.reverseArrowOfTime ⋙ D.bar := rfl

theorem bar_sq : D.bar ⋙ D.bar = 𝟭 D.AdmissibleSlice := by
  refine CategoryTheory.Functor.ext (fun X => ObjectProperty.FullSubcategory.ext
    (conjugation.sliceBar_obj_square X.obj)) ?_
  intro X Y f
  apply D.inclusion.map_injective
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom (conjugation.sliceBar_square boundaryModel) f.hom

end Domain
end Wormholes.Source.SmoothStack.GermRep.Slice
