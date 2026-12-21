module

public import Wormholes.SourceSliceComparison
public import Wormholes.SourcePinPlusIdentities
public import Wormholes.SpatialHermitianFamily

/-!
# Conjugation of reflections as maps of germs of spacetime

For a reflection natural under all the spatial 𝓧-isomorphisms in
this domain, compare its conjugate with the reflection at the
conjugate slice. The corrected (A.6) includes the twist θ.
All the equalities retain the identifications of 𝓧-structures.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection

open CategoryTheory Wormholes.Spatial
universe w u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation} {boundaryModel :
    Set ModelSpace}
  {D : Domain conjugation boundaryModel} (R : D.Reflection)

local notation "componentGerm" => D.inclusion ⋙ Slice.forget sources boundaryModel
local notation "germOf" => Functor.obj (germs sources)

def germTwist (X : D.AdmissibleSlice) : germOf X.obj.germRep ⟶ germOf X.obj.germRep :=
  (R.germ X).hom ≫ (R.germ (D.bar.obj X)).hom ≫
    eqToHom (Functor.congr_obj conjugation.germBar_square (germOf X.obj.germRep))

/-- The first relation in the corrected (A.6), with θ explicit. -/
def ConjugatesReflection : Prop :=
  ∀ X, R.germTwist (D.bar.obj X) ≫ conjugation.germBar.map (R.germ X).hom =
    (R.germ (D.bar.obj X)).hom

theorem map_twist (X : D.AdmissibleSlice) : (componentGerm).map (R.data.twistIso.hom.app X) = R.germTwist X := by
  erw [germTwist, ← Category.assoc, ← R.twistAt_germ, Boundary.HermitianData.twistOnComponent,
    (componentGerm).map_comp (R.data.twistIso.hom.app X), eqToHom_map, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

theorem conjugatesReflection_iff : R.ConjugatesReflection ↔ R.data.HermitianLaws := by
  rw [R.data.hermitianLaws_iff_conjugatesRho D.comm]
  refine forall_congr' fun X => ?_
  rw [← (componentGerm).map_injective.eq_iff, Functor.map_comp, Functor.map_comp, eqToHom_map]
  erw [eqToHom_refl, Category.comp_id, R.map_twist]
  rfl

theorem conjugatesReflection_iff_twistIdentities : R.ConjugatesReflection ↔ R.data.TwistIdentities D.comm :=
  R.conjugatesReflection_iff.trans (R.data.hermitianLaws_iff_twistIdentities D.comm)

/-- The relation with θ is equivalent to the reflection followed by its
conjugate being the identity on the germ of spacetime. -/
theorem conjugatesReflection_iff_involutive : R.ConjugatesReflection ↔ R.Involutive :=
  R.conjugatesReflection_iff.trans R.hermitianLaws_iff

/-- For a finite disjoint union, the equations of v1 with k inserted
as in `HermitianData.Equations` hold precisely when k is the twist
followed by the identification with the double conjugate. -/
theorem conjugatesReflection_family (h : R.ConjugatesReflection) (X : Boundary.{w} D.AdmissibleSlice)
    (k : X ⟶ R.data.onFamily.bar.obj (R.data.onFamily.bar.obj X)) :
    R.data.onFamily.Equations (R.data.family_laws (R.conjugatesReflection_iff.mp h)) X k ↔
      R.data.twistAt rfl X = k := by
  erw [R.data.onFamily.equations_iff, R.data.onFamily_twistOnComponent]
  rfl

end Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection
