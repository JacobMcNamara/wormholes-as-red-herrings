module

public import Wormholes.BUExtendedAntiunitarySquare
public import Wormholes.BUBarTwiceBoundary
public import Wormholes.BUExtendedSquare

/-!
# 𝒯̂ and the comparisons X → X̄̄ extending j_† and j_sym

The two pivotal structures on 𝒞_BU^fd give comparisons on all of
𝒞_BU. After the same identification of the target, their actions
on ℋ̃_B are 𝒯̂_B̄ 𝒯̂_B and 𝒯̂_B̄ 𝒯̂_B (−1)^F̂_B respectively, since
j_sym = j_† ∘ θ. They agree on a vector precisely when it is even.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 165000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (tensorators : symmetricLaws.TensoratorMatrices sectors)
  (hT : tensorators ∈ symmetricLaws.coherentTensorators sectors boundaryGeometry.unitorLaws
  boundaryGeometry.twistLaws)
variable {A B : Obj}

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "ι[" X "]" => embedding.obj d[X]
local notation "b[" f "]" => embedding.map (vNOfBordism partitionFunction traceFolds f)

attribute [local irreducible] embedding extendedMap extendedBoundary
  directSum𝒯 SectorRepresentatives.fiberOp extended𝒯 extendedUnitaryAtEmpty

local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT


local notation "ι₂[" A "]" => barTwiceEmbeddingIso symmetricLaws boundaryGeometry partitionFunction traceFolds A
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
local notation "s" => symmetricBarComponent symmetricLaws boundaryGeometry sectors

attribute [local irreducible] CBU.instCategory barTwiceEmbeddingIso extendedGrade

theorem extended𝒯_on_embedding (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (ι₂[A]).hom (𝒵map (daggerComparison ι[A]) x) = 𝒯̂ (kets.bar A) (𝒯̂ A x) :=
  (extendedMap_triangle sectors (daggerComparison ι[A]) (ι₂[A]).hom _
    (geometricBarComponent_boundary symmetricLaws boundaryGeometry partitionFunction traceFolds A) x).trans
      (extended𝒯_square symmetricLaws boundaryGeometry sectors tensorators hT A x).symm

attribute [local semireducible] CBU.instCategory

theorem extended𝒯_symmetric (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (ι₂[A]).hom (𝒵map (s ι[A]) x) =
      𝒯̂ (kets.bar A) (𝒯̂ A ((extendedGrade symmetricLaws boundaryGeometry sectors ι[A]).parity x)) := by
  rw [symmetricBarComponent, extendedMap_comp, ContinuousLinearMap.comp_apply, extendedGrade_apply]
  exact extended𝒯_on_embedding symmetricLaws boundaryGeometry sectors tensorators hT A _

theorem extended𝒯_symmetric_iff (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (ι₂[A]).hom (𝒵map (s ι[A]) x) = 𝒯̂ (kets.bar A) (𝒯̂ A x) ↔
      (extendedGrade symmetricLaws boundaryGeometry sectors ι[A]).parity x = x := by
  rw [extended𝒯_symmetric]
  exact (𝒯̂ (kets.bar A)).injective.eq_iff.trans (𝒯̂ A).injective.eq_iff

end Wormholes.TracePairingData.CBU
