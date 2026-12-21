module

public import Wormholes.TannakaEquivalence
public import Wormholes.BUFiberComparison
public import Wormholes.BUQFTHilbert

/-!
# The full unitary symmetry group acts on the sector fiber functor
-/

@[expose] public noncomputable section

open CategoryTheory
namespace Wormholes.TracePairingData

open scoped CBU CBUvN

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {spatial : bordisms.SpatialData} {disjointUnion :
    bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {symmetricLaws : boundaryOps.SymmetricLaws} {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction}

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000


/-- The analytic identities needed to reconstruct the given QFT follow
from the categorical gluing identities. -/
abbrev FunctorialQFT.analyticModel (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)
    (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry) :=
  QFTWithSpinStatistics.realization
    (𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics
      symmetricLaws.toGluingIdentities.isomorphismsOnCylinders boundaryGeometry.twistLaws)
    symmetricLaws.toGluingIdentities.isomorphismsOnCylinders

namespace CBU.FiberRestriction

variable {sectors : SectorRepresentatives bordisms partitionFunction
  symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {tensorators : symmetricLaws.TensoratorMatrices sectors} (e : FiberRestriction.{h} symmetricLaws
    boundaryGeometry sectors tensorators 𝒵)
  (J : (𝒵.analyticModel symmetricLaws boundaryGeometry).symmetryExtension)
  {X Y V : CBU.{h} bordisms partitionFunction symmetricLaws.toGluingIdentities.presentation.traceFolds}
  {A B : Obj}

local notation "traceFolds" => symmetricLaws.toGluingIdentities.presentation.traceFolds
set_option quotPrecheck false in
local notation "presentation" => (𝒵.analyticModel symmetricLaws boundaryGeometry).presentation
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "u₀" => e.comparison presentation J
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap extendedPair extendedGrade comparison

/-- Conjugate the action by the unique natural unitary extending the
comparison on boundary objects. -/
def action (X : CBU.{h} bordisms partitionFunction traceFolds) :
    (𝒵.analyticModel symmetricLaws boundaryGeometry).Aut →* (𝒵obj X ≃ₗᵢ[ℂ] 𝒵obj X) where
  toFun g := ((u₀ X).trans (Realization.completedAction J X g)).trans (u₀ X).symm
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change (u₀ X).symm (Realization.completedAction J X 1 (u₀ X x)) = x
    rw [map_one]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  map_mul' g k := by
    apply LinearIsometryEquiv.ext
    intro x
    let ρ := Realization.completedAction J X
    change (u₀ X).symm (ρ (g*k) (u₀ X x)) =
      (u₀ X).symm (ρ g (u₀ X ((u₀ X).symm (ρ k (u₀ X x)))))
    rw [LinearIsometryEquiv.apply_symm_apply, map_mul]
    rfl

theorem comparison_action (g : (𝒵.analyticModel symmetricLaws boundaryGeometry).Aut) (x : 𝒵obj X) :
    u₀ X (e.action J X g x) = Realization.completedAction J X g (u₀ X x) :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem action_natural (f : X ⟶ Y) (g : (𝒵.analyticModel symmetricLaws boundaryGeometry).Aut) (x : 𝒵obj X) :
    e.action J Y g (𝒵map f x) = 𝒵map f (e.action J X g x) := by
  apply (u₀ Y).injective
  erw [e.comparison_action, e.comparison_natural presentation J, e.comparison_natural presentation J,
    e.comparison_action, Realization.completedAction_natural]

theorem action_on_embedding (g : (𝒵.analyticModel symmetricLaws boundaryGeometry).Aut) (x : 𝒵obj ι[A]) :
    e.val A (e.action J ι[A] g x) = 𝒵.action A g (e.val A x) := by
  apply (J.restrictionUnitary d[A]).injective
  erw [← e.comparison_onManifold presentation J, e.comparison_action, e.comparison_onManifold presentation J]
  exact Realization.completedAction_restriction J d[A] g (e.val A x)

theorem action_continuous (x : 𝒵obj X) : Continuous (fun g => e.action J X g x) :=
  (u₀ X).symm.continuous.comp (Realization.completedAction_continuous J X (u₀ X x))

end CBU.FiberRestriction
end Wormholes.TracePairingData
