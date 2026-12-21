module
public import Wormholes.HSProjectorOperations

/-!
# Adjoint identities for composition of represented arrows

Postcomposition acts by the underlying continuous operator. Precomposition
is its dagger-conjugate counterpart, giving the corresponding Hilbert
adjoint identity for arbitrary supported arrows.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData.ProjectorImage.HSProjector

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds}

/-- Postcomposition and postcomposition by the categorical dagger are adjoints. -/
theorem outKet_inner_postcomp (x : X.HSProjector)
    (a : Y ⟶ V) (f : X ⟶ Y) (g : X ⟶ V) :
    inner ℂ (x.outKet (f ≫ a)) (x.outKet g) =
      inner ℂ (x.outKet f) (x.outKet (g ≫ imageDagger partitionFunction traceFolds a)) := by
  change inner ℂ (a.val X.obj (x.outKet f)) (x.outKet g) =
    inner ℂ (x.outKet f) ((a.val X.obj).adjoint (x.outKet g))
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- Precomposition and precomposition by the categorical dagger are adjoints. -/
theorem outKet_inner_precomp (x : X.HSProjector) (cylinders : bordisms.CylinderSemigroup)
    (v : V.HSProjector) (y : Y.HSProjector) (a : V ⟶ X) (f : X ⟶ Y) (g : V ⟶ Y) :
    inner ℂ (v.outKet (a ≫ f)) (v.outKet g) =
      inner ℂ (x.outKet f) (x.outKet (imageDagger partitionFunction traceFolds a ≫ g)) := by
  have h := y.outKet_inner_postcomp (imageDagger partitionFunction traceFolds a)
    (imageDagger partitionFunction traceFolds f) (imageDagger partitionFunction traceFolds g)
  rw [← imageDagger_comp, ← imageDagger_comp,
    v.outKet_dagger cylinders y, v.outKet_dagger cylinders y,
    x.outKet_dagger cylinders y, x.outKet_dagger cylinders y, bordisms.dagger_inner, bordisms.dagger_inner] at h
  exact star_injective h

end Wormholes.TracePairingData.ProjectorImage.HSProjector
