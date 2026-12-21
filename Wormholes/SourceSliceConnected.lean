module

public import Wormholes.SourceSliceComparison
public import Wormholes.SourceReflectionOnComponents
public import Wormholes.SourceCylinderModelConnected

/-!
# Involutivity for connected spatial 𝓧-manifolds

In the special case of a natural choice of ρ for every spatial
𝓧-isomorphism, it suffices to check that the corresponding reflection
and its conjugate compose to the identity on the 𝓧-manifold ℝ × B
for each connected B. This criterion is independent of ζ.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection

open CategoryTheory Wormholes.Spatial Bordism
universe u v h v' u' b w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation} {boundaryModel :
    Set ModelSpace}
  {D : Domain conjugation boundaryModel} (R : D.Reflection)
  (W : ConnectedModels.{u,v,h,v',u',_,_,w,b} conjugation R.data D.inclusion R.eb R.et)

theorem hermitianLaws_iff_connected :
    R.data.HermitianLaws ↔ ∀ X, (W.reflect X).Involutive :=
  R.hermitianLaws_iff.trans <| forall_congr' fun X =>
    (R.singleton_iff X (W.model X) (W.reflect X) (W.hermitian X)).symm

/-- In particular any choice of the finite models gives the same test. -/
theorem hermitianLaws_iff_finite
    (cylinderModels : CylinderModels.{u,v,h,v',u',_,_,w,b} conjugation R.data D.inclusion R.eb R.et) :
    R.data.HermitianLaws ↔ ∀ B, (cylinderModels.reflect B).Involutive := by
  rw [R.hermitianLaws_iff]
  constructor
  · intro h B
    exact (R.cylinderModel_iff (cylinderModels.model B) _ (cylinderModels.hermitian B)).mpr fun i =>
      h (B.piece i)
  · intro h X
    exact (R.singleton_iff X (cylinderModels.model (Boundary.singleton X)) _ (cylinderModels.hermitian _)).mp
      (h _)

theorem connected_iff_finite :
    (∀ X, (W.reflect X).Involutive) ↔ ∀ B, (W.finite.reflect B).Involutive :=
  (R.hermitianLaws_iff_connected W).symm.trans (R.hermitianLaws_iff_finite W.finite)

include W in
theorem fixesSlices : R.FixesSlices := by
  intro X x
  rw [← R.rhoGerm_eq]
  exact (W.model X).rho_fixed conjugation R.data R.eb R.et (W.reflect X) (W.hermitian X) PUnit.unit x

end Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection
