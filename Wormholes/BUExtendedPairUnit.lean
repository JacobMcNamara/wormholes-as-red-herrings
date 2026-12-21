module

public import Wormholes.BUExtendedComparison
public import Wormholes.BUExtendedSquare
public import Wormholes.BUEmbeddingTensorUnit
public import Wormholes.FiberGenUnit

/-!
# The unit isomorphisms for the fiber functor

For an object B coming from a spatial manifold, the inverse unit
isomorphism tensors a vector with 1 ∈ 𝒵(∅) ≃ ℂ. For the image of
a projection on a Hilbert sum, check the same equation after inclusion
in the sum and projection onto each summand.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 135000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (tensorators :
    symmetricLaws.TensoratorMatrices sectors)
  (hT : tensorators ∈ symmetricLaws.linearSolutions sectors boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws)

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "boundaryEquiv" => extendedBoundary sectors cylinders
local notation "ιL" => insertL symmetricLaws boundaryGeometry.unitorLaws
local notation "ιR" => insertR symmetricLaws boundaryGeometry.unitorLaws
local notation "extendedTensorator" => extendedPair symmetricLaws sectors tensorators
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] extendedMap tensor tensorMap extendedPair
  extendedBoundary extendedUnitaryAtEmpty insertL insertR embeddingTensor

section
attribute [local irreducible] CBU.instCategory

include hT in
theorem extendedPair_unitL_embedding (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (ιL (embedding.obj d[A])).hom x =
      (extendedTensorator 𝕀 (embedding.obj d[A])).pure ((extendedUnitaryAtEmpty.{w} sectors cylinders
        spatial).symm 1) x := by
  have a := extendedMap_triangle sectors (cylinders := cylinders) _ _ _ (embeddingTensor_insertL.{w}
    symmetricLaws boundaryGeometry.unitorLaws d[A]) x
  have b := extendedBoundary_post symmetricLaws sectors (boundaryOps.unitL A) x
  have c := extendedPair_restrict symmetricLaws sectors tensorators spatial.empty A
    ((extendedUnitaryAtEmpty.{w} sectors cylinders spatial).symm 1) x
  have d := c.trans (congrArg (fun v => symmetricLaws.fiberPure sectors tensorators spatial.empty A v
    (boundaryEquiv A x))
    (extendedBoundary_one.{w} sectors cylinders spatial))
  apply extendedMap_iso_injective sectors (cylinders := cylinders)
    (embeddingTensor.{w} symmetricLaws d[spatial.empty] d[A])
  apply (boundaryEquiv (disjointUnion.obj spatial.empty A)).injective
  exact (congrArg (boundaryEquiv (disjointUnion.obj spatial.empty A)) a).trans
    (b.trans ((symmetricLaws.fiberPure_unitL sectors tensorators boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws hT A (boundaryEquiv A x)).trans d.symm))

include hT in
theorem extendedPair_unitR_embedding (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map (ιR (embedding.obj d[A])).hom x =
      (extendedTensorator (embedding.obj d[A]) 𝕀).pure x ((extendedUnitaryAtEmpty.{w} sectors cylinders
        spatial).symm 1) := by
  have a := extendedMap_triangle sectors (cylinders := cylinders) _ _ _ (embeddingTensor_insertR.{w}
    symmetricLaws boundaryGeometry.unitorLaws d[A]) x
  have b := extendedBoundary_post symmetricLaws sectors (boundaryOps.unitR A) x
  have c := extendedPair_restrict symmetricLaws sectors tensorators A spatial.empty x
    ((extendedUnitaryAtEmpty.{w} sectors cylinders spatial).symm 1)
  have d := c.trans (congrArg (fun v => symmetricLaws.fiberPure sectors tensorators A spatial.empty
    (boundaryEquiv A x) v)
    (extendedBoundary_one.{w} sectors cylinders spatial))
  apply extendedMap_iso_injective sectors (cylinders := cylinders) (embeddingTensor.{w} symmetricLaws d[A]
    d[spatial.empty])
  apply (boundaryEquiv (disjointUnion.obj A spatial.empty)).injective
  exact (congrArg (boundaryEquiv (disjointUnion.obj A spatial.empty)) a).trans
    (b.trans ((symmetricLaws.fiberPure_unitR sectors tensorators boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws hT A (boundaryEquiv A x)).trans d.symm))

end

private theorem extendedInsertion_eq {X Y : CBU.{w} bordisms partitionFunction traceFolds} (j : X ≅ Y)
    (x : 𝒵obj X) (z : 𝒵obj Y)
    (h : ∀ i, 𝒵map (dagger (X.summandToImage i)) (𝒵map j.inv z) = 𝒵map (dagger (X.summandToImage i)) x) :
    𝒵map j.hom x = z := by
  have hx : 𝒵map j.inv z - x = 0 := by
    apply extendedManifold_total sectors cylinders X
    intro i
    rw [map_sub, h i, sub_self]
  exact (congrArg (𝒵map j.hom) (sub_eq_zero.mp hx).symm).trans (extendedMap_iso_cancel sectors j z)

include hT in
theorem extendedPair_unitL (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    𝒵map (ιL X).hom x = (extendedTensorator 𝕀 X).pure ((extendedUnitaryAtEmpty.{w} sectors cylinders
      spatial).symm 1) x := by
  apply extendedInsertion_eq sectors (ιL X)
  intro i
  let f := dagger (X.summandToImage i)
  let v : 𝒵obj (tensorUnit.{w} spatial partitionFunction traceFolds) :=
    (extendedUnitaryAtEmpty sectors cylinders spatial).symm 1
  have hv := extendedMap_id_apply sectors (cylinders := cylinders) (tensorUnit.{w} spatial partitionFunction
    traceFolds) v
  have h₁ := extendedMap_square sectors (cylinders := cylinders) (ιL X).inv f (𝟙 𝕀 ⊠ₘ f) _
    (removeL_natural symmetricLaws boundaryGeometry.unitorLaws f).symm ((extendedTensorator 𝕀 X).pure v x)
  have h₂ := extendedPair_natural symmetricLaws sectors tensorators (𝟙 𝕀) f v x
  rw [hv] at h₂
  have h₃ := extendedPair_unitL_embedding symmetricLaws boundaryGeometry sectors tensorators hT
    (X.ambient.summandObject i).obj (𝒵map f x)
  let j := ιL (embedding.{w}.obj (X.ambient.summandObject i))
  exact h₁.trans ((congrArg (𝒵map j.inv) (h₂.trans h₃.symm)).trans
    (extendedMap_iso_cancel sectors j.symm (𝒵map f x)))

include hT in
theorem extendedPair_unitR (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    𝒵map (ιR X).hom x = (extendedTensorator X 𝕀).pure x ((extendedUnitaryAtEmpty.{w} sectors cylinders
      spatial).symm 1) := by
  apply extendedInsertion_eq sectors (ιR X)
  intro i
  let f := dagger (X.summandToImage i)
  let v : 𝒵obj (tensorUnit.{w} spatial partitionFunction traceFolds) :=
    (extendedUnitaryAtEmpty sectors cylinders spatial).symm 1
  have hv := extendedMap_id_apply sectors (cylinders := cylinders) (tensorUnit.{w} spatial partitionFunction
    traceFolds) v
  have h₁ := extendedMap_square sectors (cylinders := cylinders) (ιR X).inv f (f ⊠ₘ 𝟙 𝕀) _
    (removeR_natural symmetricLaws boundaryGeometry.unitorLaws f).symm ((extendedTensorator X 𝕀).pure x v)
  have h₂ := extendedPair_natural symmetricLaws sectors tensorators f (𝟙 𝕀) x v
  rw [hv] at h₂
  have h₃ := extendedPair_unitR_embedding symmetricLaws boundaryGeometry sectors tensorators hT
    (X.ambient.summandObject i).obj (𝒵map f x)
  let j := ιR (embedding.{w}.obj (X.ambient.summandObject i))
  exact h₁.trans ((congrArg (𝒵map j.inv) (h₂.trans h₃.symm)).trans
    (extendedMap_iso_cancel sectors j.symm (𝒵map f x)))

end Wormholes.TracePairingData.CBU
