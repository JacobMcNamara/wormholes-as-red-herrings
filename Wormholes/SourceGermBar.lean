module

public import Wormholes.SourceGermRepBar
public import Wormholes.SourceGermClosed

/-!
# Conjugation on germs of spacetime

The localization inverts shrinkings, including their conjugates.
Its strict universal property gives conjugation on germs and identifies
its square with the identity functor. On entire manifolds this action
agrees with the original conjugation of 𝓧-structures.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.Conjugation

open CategoryTheory GermRep

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} (conjugation : sources.Conjugation)

theorem barGermRep_inverts : (shrink sources).IsInvertedBy (conjugation.barGermRep ⋙ germs sources) :=
  fun _ _ f hf => shrink_iso _ ((conjugation.barGermRep_shrink f).mpr hf)

def germBar : (shrink sources).Localization ⥤ (shrink sources).Localization :=
  Localization.Construction.lift (conjugation.barGermRep ⋙ germs sources) conjugation.barGermRep_inverts

theorem germBar_fac : germs sources ⋙ conjugation.germBar = conjugation.barGermRep ⋙ germs sources :=
  Localization.Construction.fac _ conjugation.barGermRep_inverts

@[simp] theorem germBar_obj (X : sources.GermRep) :
    conjugation.germBar.obj ((germs sources).obj X) = (germs sources).obj (conjugation.barGermRep.obj X) := rfl

@[simp] theorem germBar_map {X Y : sources.GermRep} (f : X ⟶ Y) :
    conjugation.germBar.map ((germs sources).map f) = (germs sources).map (conjugation.barGermRep.map f) := by
  have h := Functor.congr_hom conjugation.germBar_fac f
  change conjugation.germBar.map ((germs sources).map f) = 𝟙 _ ≫
    (germs sources).map (conjugation.barGermRep.map f) ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact h

theorem germBar_square : conjugation.germBar ⋙ conjugation.germBar = 𝟭 (shrink sources).Localization := by
  apply Localization.Construction.uniq (W := shrink sources)
  change germs sources ⋙ conjugation.germBar ⋙ conjugation.germBar = germs sources ⋙ 𝟭 _
  rw [← Functor.assoc, conjugation.germBar_fac, Functor.assoc, conjugation.germBar_fac,
    ← Functor.assoc, conjugation.barGermRep_square, Functor.id_comp, Functor.comp_id]

def germReflection : (shrink sources).Localization ≌ (shrink sources).Localization :=
  CategoryTheory.Equivalence.mk conjugation.germBar conjugation.germBar
    (eqToIso conjugation.germBar_square.symm) (eqToIso conjugation.germBar_square)

theorem barGermRep_full : wholeManifold sources ⋙ conjugation.barGermRep = conjugation.bar ⋙ wholeManifold
    sources := rfl

theorem germBar_full : fullGerm sources ⋙ conjugation.germBar = conjugation.bar ⋙ fullGerm sources := by
  unfold fullGerm
  rw [Functor.assoc, conjugation.germBar_fac, ← Functor.assoc, conjugation.barGermRep_full, Functor.assoc]

end Wormholes.Source.SmoothStack.Conjugation
