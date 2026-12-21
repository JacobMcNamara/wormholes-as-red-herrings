module

public import Wormholes.TannakaAction

/-!
# The central order-two symmetry acts by the canonical sector grading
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
local notation "fermionGrading" => extendedGrade symmetricLaws boundaryGeometry sectors
local infixr:70 " ⊠ " => CBU.tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap extendedPair extendedGrade comparison

local notation "Γ" => QFTWithCylinderIdentities.Aut (Realization.toQFTWithCylinderIdentities
  (𝒵.analyticModel symmetricLaws boundaryGeometry))
local notation "ρ" => e.action J
set_option quotPrecheck false in
local notation "z₀" => (𝒵.analyticModel symmetricLaws boundaryGeometry).gradedTensor.paritySymmetry
attribute [local irreducible] action


theorem action_fixes_one (g : Γ) :
    ρ ι[spatial.empty] g ((extendedUnitaryAtEmpty sectors cylinders spatial).symm 1) =
      (extendedUnitaryAtEmpty sectors cylinders spatial).symm 1 := by
  apply (e.val spatial.empty).injective
  erw [e.action_on_embedding, e.preservesUnit]
  exact 𝒵.evolution.symmetry_fixes_one 𝒵.gradedFactorization.constraints g

theorem action_parity_on_embedding (x : 𝒵obj ι[A]) :
    ρ ι[A] z₀ x = (fermionGrading ι[A]).parity x := by
  apply (e.val A).injective
  erw [e.action_on_embedding, e.parity]
  rfl

theorem action_parity (x : 𝒵obj X) :
    ρ X z₀ x = (fermionGrading X).parity x := by
  have h : (ρ X z₀).toLinearIsometry.toContinuousLinearMap =
      (fermionGrading X).parity.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (incomingVector_dense sectors cylinders X))
    rintro _ ⟨a,rfl⟩
    change ρ X z₀ (𝒵map a.hom a.vec) = (fermionGrading X).parity (𝒵map a.hom a.vec)
    erw [e.action_natural, e.action_parity_on_embedding, extendedGrade_natural]
  exact DFunLike.congr_fun h x

theorem comparison_parity (x : 𝒵obj X) :
    u₀ X ((fermionGrading X).parity x) = Realization.completedAction J X z₀ (u₀ X x) := by
  erw [← e.action_parity J, e.comparison_action]

end CBU.FiberRestriction
end Wormholes.TracePairingData
