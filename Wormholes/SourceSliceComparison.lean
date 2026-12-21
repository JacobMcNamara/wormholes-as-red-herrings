module

public import Wormholes.SourceSliceReflection
public import Wormholes.SpatialHermitianEquations

/-!
# Reflection and the twist on spatial 𝓧-manifolds

This module treats the special case of a Hermitian structure chosen
naturally for every 𝓧-isomorphism in a full subgroupoid. For general
admissible pairs and unitary isomorphisms see SourceHermitianSlice.

After forgetting the arrow of time, the reflection followed by its
conjugate is the identity. Following it by the Hermitian structure
chosen at the conjugate slice gives the twist. The two agree exactly
when θ is trivial.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection

open CategoryTheory Wormholes.Spatial
universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {conjugation : sources.Conjugation}
    {boundaryModel : Set ModelSpace}
  {D : Domain conjugation boundaryModel} (R : D.Reflection)

local notation "componentGerm" => D.inclusion ⋙ Slice.forget sources boundaryModel
local notation "germOf" => Functor.obj (germs sources)

/-- The twist uses the chosen Hermitian structure at the conjugate slice. -/
theorem twistAt_germ (X : D.AdmissibleSlice) :
    (componentGerm).map (R.data.twistOnComponent X) = (R.germ X).hom ≫ (R.germ (D.bar.obj X)).hom := by
  have h := congrArg (componentGerm).map (R.data.inverseDualCompRho_eq_twistOnComponent X)
  erw [Functor.map_comp, Functor.map_comp (f := R.data.twistOnComponent X), eqToHom_map, eqToHom_refl,
    Category.comp_id] at h
  exact h.symm

/-- To compare with v1, insert k : X ⟶ X̄̄ in (3.19), (A.3) and (A.6)
as in `HermitianData.Equations`. These equations hold precisely when
the map of germs induced by k is the composite of the reflections at
X and X̄, i.e. the map induced by θ_X after identifying X̄̄ with X. -/
theorem equations_iff_germ (h : R.Involutive) (X : D.AdmissibleSlice)
    (k : X ⟶ D.bar.obj (D.bar.obj X)) :
    R.data.Equations (R.hermitianLaws h) X k ↔
      (componentGerm).map k = (R.germ X).hom ≫ (R.germ (D.bar.obj X)).hom := by
  erw [R.data.equations_iff, ← R.twistAt_germ]
  exact eq_comm.trans (componentGerm).map_injective.eq_iff.symm

theorem twist_germ (h : R.Involutive) (X : D.AdmissibleSlice) :
    (componentGerm).map (R.data.twistIso.hom.app X) ≫ (R.germ X).hom ≫ conjugation.germBar.map (R.germ X).hom =
      (R.germ X).hom ≫ (R.germ (D.bar.obj X)).hom := by
  erw [h X, ← R.twistAt_germ, Boundary.HermitianData.twistOnComponent,
    (componentGerm).map_comp (R.data.twistIso.hom.app X), eqToHom_map]
  rfl

/-- Conjugating the reflection gives the chosen reflection at the
conjugate slice exactly when θ is the identity. -/
theorem twist_trivial_iff (h : R.Involutive) (X : D.AdmissibleSlice) :
    R.data.twistIso.hom.app X = 𝟙 X ↔
      (R.germ (D.bar.obj X)).hom = conjugation.germBar.map (R.germ X).hom := by
  erw [← (componentGerm).map_injective.eq_iff, (componentGerm).map_id,
    ← cancel_mono ((R.germ X).hom ≫ conjugation.germBar.map (R.germ X).hom),
    R.twist_germ h, Category.id_comp, cancel_epi]
  rfl

def FixesSlices : Prop :=
  ∀ (X : D.AdmissibleSlice) (x : X.obj.germRep.carrier),
    conjugation.subsetHomeo X.obj.germRep
      (point (Y := conjugation.barGermRep.obj X.obj.germRep) (R.germ X).hom x) = x

/-- The two maps agree on the slice as a space. This test alone cannot
establish the previous equality of boundary identifications. -/
theorem twist_fixes (h : R.Involutive) (hf : R.FixesSlices) (X : D.AdmissibleSlice)
    (x : X.obj.germRep.carrier) : point (X := X.obj.germRep) (Y := X.obj.germRep)
      ((componentGerm).map (R.data.twistIso.hom.app X)) x = x := by
  let Y := conjugation.barGermRep.obj X.obj.germRep
  let Z := conjugation.barGermRep.obj Y
  let f : germOf X.obj.germRep ⟶ germOf Y := (R.germ X).hom
  let g : germOf Y ⟶ germOf Z := (R.germ (D.bar.obj X)).hom
  let t : germOf X.obj.germRep ⟶ germOf X.obj.germRep := (componentGerm).map (R.data.twistIso.hom.app X)
  have k : t ≫ f ≫ conjugation.germBar.map f = f ≫ g := R.twist_germ h X
  have e := congrArg (fun u : germOf X.obj.germRep ⟶ germOf Z =>
    conjugation.subsetHomeo X.obj.germRep (conjugation.subsetHomeo Y (point u x))) k
  have hg (y : Y.carrier) : conjugation.subsetHomeo Y (point g y) = y := hf (D.bar.obj X) y
  have ha (a : X.obj.germRep.carrier) : conjugation.subsetHomeo X.obj.germRep (point f a) = a := hf X a
  erw [point_comp t (f ≫ conjugation.germBar.map f), point_comp f (conjugation.germBar.map f),
    point_comp f g, conjugation.bar_point f, hg, ha, ha] at e
  exact e.trans (ha x)

end Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection
