module
public import Wormholes.SectorInnerProduct
public import Wormholes.HSProjectorRank

/-!
# Equality of the ranks of a minimal projector in two theories

For μ represented by a minimal projector P, the ranks in the two theories
are both the squared Hilbert–Schmidt norm of the same P. Choose unitaries
between these images. This gives a comparison on the full Hilbert spaces
intertwining all bordisms. The choices need not satisfy (9.12).
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData.EuclideanEvolution

universe h h' b b' e e'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders} {evolution₂ :
    EuclideanEvolution.{h'} spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
  (K : ∀ A B, HomKetData.{h,b,e} evolution₁ A B)
  (J : ∀ A B, HomKetData.{h',b',e'} evolution₂ A B)
  {I : Type*} (W : I → ProjectorImage bordisms partitionFunction traceFolds)


theorem sector_rank_eq {X : ProjectorImage bordisms partitionFunction traceFolds} (hx : X.IsMinimal) :
    Module.finrank ℂ (imageHilbert K X) =
      Module.finrank ℂ (imageHilbert J X) := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hx
  have h := (hsNormSq_eq_rank K X.isProjector ha).symm.trans (hsNormSq_eq_rank J X.isProjector ha)
  exact_mod_cast h

def compareSector {X : ProjectorImage bordisms partitionFunction traceFolds} (hx : X.IsMinimal) :
    imageHilbert K X ≃ₗᵢ[ℂ] imageHilbert J X := by
  let _ : FiniteDimensional ℂ (imageHilbert K X) :=
    finiteDimensional_projSpace_lift_of_minimal K hx
  let _ : FiniteDimensional ℂ (imageHilbert J X) :=
    finiteDimensional_projSpace_lift_of_minimal J hx
  let e := finCongr (sector_rank_eq K J hx)
  exact ((stdOrthonormalBasis ℂ (imageHilbert K X)).reindex e).repr.trans
    (stdOrthonormalBasis ℂ (imageHilbert J X)).repr.symm

variable (η : ∀ i, imageHilbert K (W i) ≃ₗᵢ[ℂ] imageHilbert J (W i))

theorem sector_unitary_of_dense (hminimal : ∀ i, (W i).IsMinimal)
    (hsep : ∀ i j, i ≠ j → ∀ f : W i ⟶ W j, f = 0)
    (A : Obj)
    (hdK : (Submodule.span ℂ (Set.range (imageVector K W A))).topologicalClosure = ⊤)
    (hdJ : (Submodule.span ℂ (Set.range (imageVector J W A))).topologicalClosure = ⊤) :
    ∃ u : evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A,
      ∀ v, u (imageVector K W A v) = imageVector J W A (mapImageVectorData K J W η A v) := by
  refine (existsUnique_minimalRealizationEquiv (imageVector K W A)
    ((imageVector J W A) ∘ (mapImageVectorData K J W η A)) hdK ?_
    (sector_gram K J W η hminimal hsep A)).exists
  rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

theorem sector_unitary_intertwines (u : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A)
    (hu : ∀ A v, u A (imageVector K W A v) = imageVector J W A (mapImageVectorData K J W η A v))
    (hd : ∀ A, (Submodule.span ℂ (Set.range (imageVector K W A))).topologicalClosure = ⊤)
    {A B : Obj} {leftFamily : bordisms.LeftFamily partitionFunction A B}
      (hT : InBicommutant partitionFunction traceFolds leftFamily) (x : evolution₁.stateSpace A) :
    u B (lift K hT x) = lift J hT (u A x) := by
  have he : (u B).toContinuousLinearEquiv.toContinuousLinearMap.comp (lift K hT) =
      (lift J hT).comp (u A).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr (hd A))
    rintro _ ⟨v, rfl⟩
    change u B (lift K hT (imageVector K W A v)) = lift J hT (u A (imageVector K W A v))
    rw [imageVector_natural K W hT, hu B, hu A, imageVector_natural J W hT]
    rfl
  exact DFunLike.congr_fun he x

end Wormholes.TracePairingData.EuclideanEvolution
