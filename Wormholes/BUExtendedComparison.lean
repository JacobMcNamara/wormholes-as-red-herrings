module

public import Wormholes.BUExtendedPair
public import Wormholes.BUExtendedTensorUnit

/-!
# Restriction to spatial manifolds and fermion parity

The unitary 𝒵(ιA) ≃ ℋ̃_A intertwines the tensor product maps.
It is the same unitary used to compare the functors and their
values at ∅.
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

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders

variable (tensorators : symmetricLaws.TensoratorMatrices sectors) {A B C V : Obj}

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "boundaryEquiv" => extendedBoundary sectors cylinders
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap boundaryPair tensor tensorMap extendedPair extendedGrade extendedBoundary

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

theorem extendedMap_id_apply (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    𝒵map (𝟙 X) x = x := by rw [extendedMap_id, ContinuousLinearMap.id_apply]

private theorem strip_pair_id (X Y : CBU.{w} bordisms partitionFunction traceFolds)
    (p q : HilbertPair (𝒵obj X) (𝒵obj Y) (𝒵obj (X ⊠ Y))) (x : 𝒵obj X) (y : 𝒵obj Y)
    (h : p.pure (𝒵map (𝟙 X) x) (𝒵map (𝟙 Y) y) = 𝒵map (𝟙 X ⊠ₘ 𝟙 Y) (q.pure x y)) :
    p.pure x y = q.pure x y := by
  have hxy := extendedMap_id_apply sectors (cylinders := cylinders) (X ⊠ Y) (q.pure x y)
  rw [← tensorMap_id symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.coherent.gluing] at hxy
  exact (congrArg₂ (fun v w => p.pure v w)
    (extendedMap_id_apply sectors X x).symm (extendedMap_id_apply sectors Y y).symm).trans (h.trans hxy)

theorem extendedPair_boundary (A B : Obj) (x : 𝒵obj (embedding.{w}.obj d[A]))
    (y : 𝒵obj (embedding.{w}.obj d[B])) :
    (extendedPair symmetricLaws sectors tensorators (embedding.obj d[A]) (embedding.obj d[B])).pure x y =
    (boundaryPair symmetricLaws sectors tensorators A B).pure x y := by
  exact strip_pair_id symmetricLaws sectors _ _ (extendedPair symmetricLaws sectors tensorators _ _)
    (boundaryPair symmetricLaws sectors tensorators A B) x y
    (extendedPair_incoming symmetricLaws sectors tensorators
      (X := embedding.{w}.obj d[A]) (Y := embedding.{w}.obj d[B]) ⟨A, 𝟙 _, x⟩ ⟨B, 𝟙 _, y⟩)

theorem extendedMap_iso_cancel (i : X ≅ Y) (x : 𝒵obj Y) :
    𝒵map i.hom (𝒵map i.inv x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, Iso.inv_hom_id, extendedMap_id]
  rfl

theorem boundaryOutput_restrict (A B : Obj) (z : sectors.extendedHilbert cylinders (disjointUnion.obj A B)) :
    extendedBoundary.{w} sectors cylinders (disjointUnion.obj A B) (𝒵map (embeddingTensor symmetricLaws d[A]
      d[B]).hom
      (boundaryOutput symmetricLaws sectors A B z)) = z := by
  rw [boundaryOutput_apply, extendedMap_iso_cancel, LinearIsometryEquiv.apply_symm_apply]

theorem extendedPair_restrict (A B : Obj) (x : 𝒵obj (embedding.{w}.obj d[A]))
    (y : 𝒵obj (embedding.{w}.obj d[B])) :
    boundaryEquiv (disjointUnion.obj A B) (𝒵map (embeddingTensor symmetricLaws d[A] d[B]).hom
      ((extendedPair symmetricLaws sectors tensorators (embedding.obj d[A]) (embedding.obj d[B])).pure x y)) =
      symmetricLaws.fiberPure sectors tensorators A B (boundaryEquiv A x) (boundaryEquiv B y) := by
  exact (congrArg (fun v => boundaryEquiv (disjointUnion.obj A B) (𝒵map (embeddingTensor symmetricLaws d[A]
    d[B]).hom v))
      ((extendedPair_boundary symmetricLaws sectors tensorators A B x y).trans (boundaryPair_pure symmetricLaws
        sectors tensorators A B x y))).trans
    (boundaryOutput_restrict symmetricLaws sectors A B ((symmetricLaws.fiberHilbertPair sectors tensorators
      A B).pure (boundaryEquiv A x) (boundaryEquiv B y)))

theorem extendedPair_grade (x : 𝒵obj X) (y : 𝒵obj Y) :
    (extendedGrade symmetricLaws boundaryGeometry sectors (X ⊠ Y)).parity ((extendedPair symmetricLaws sectors
      tensorators X Y).pure x y) =
    (extendedPair symmetricLaws sectors tensorators X Y).pure ((extendedGrade symmetricLaws boundaryGeometry
      sectors X).parity x)
      ((extendedGrade symmetricLaws boundaryGeometry sectors Y).parity y) := by
  rw [extendedGrade_apply, extendedGrade_apply, extendedGrade_apply, completedTwist_tensor,
    extendedPair_natural]

end Wormholes.TracePairingData.CBU
