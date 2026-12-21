module

public import Wormholes.BUIncomingAntiunitary
public import Wormholes.BUBarIncomingTotal
public import Wormholes.BUAntiunitaryGram

/-!
# Extending 𝒯̂ to all objects of 𝒞_BU

For f from a spatial manifold A to X, naturality prescribes the
action on the image of f in terms of 𝒯̂_A and f̄. These images span
a dense subspace. Conjugation of inner products and density on both
sides give a unique antiunitary.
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
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws
local notation "r[" A "]" => eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction
  traceFolds A)
local notation "𝒯̂" => extended𝒯 symmetricLaws boundaryGeometry sectors tensorators hT

attribute [local irreducible] embedding extendedMap extended𝒯 barMap barObject

variable {X Y : CBU.{w} bordisms partitionFunction traceFolds}

local notation "t" => manifold𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
attribute [local irreducible] manifold𝒯

theorem exists_completed𝒯 (X : CBU.{w} bordisms partitionFunction traceFolds) :
    ∃ e : 𝒵obj X ≃ₗᵢ⋆[ℂ] 𝒵obj (conjugateObj X), ∀ a : Incoming sectors cylinders X,
      e (incomingVector sectors cylinders X a) = conjugateIncoming symmetricLaws boundaryGeometry sectors
        tensorators hT X a :=
  exists_antiunitary_of_gram (incomingVector sectors cylinders X)
    (conjugateIncoming symmetricLaws boundaryGeometry sectors tensorators hT X)
    (incomingVector_dense sectors cylinders X) (barIncoming_total symmetricLaws boundaryGeometry sectors X t)
    (conjugateIncoming_gram symmetricLaws boundaryGeometry sectors tensorators hT)

def completed𝒯 (X : CBU.{w} bordisms partitionFunction traceFolds) : 𝒵obj X ≃ₗᵢ⋆[ℂ] 𝒵obj (conjugateObj X) :=
  (exists_completed𝒯 symmetricLaws boundaryGeometry sectors tensorators hT X).choose

local notation "𝒯" => completed𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
attribute [local irreducible] completed𝒯

theorem completed𝒯_incoming (a : Incoming sectors cylinders X) :
    𝒯 X (incomingVector sectors cylinders X a) = 𝒵map (conjugateMap a.hom) (t a.manifold a.vec) := by
  unfold completed𝒯
  exact (exists_completed𝒯 symmetricLaws boundaryGeometry sectors tensorators hT X).choose_spec a

theorem completed𝒯_map (f : embedding.{w}.obj d[A] ⟶ X)
    (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒯 X (𝒵map f x) = 𝒵map (conjugateMap f) (t A x) :=
  completed𝒯_incoming symmetricLaws boundaryGeometry sectors tensorators hT (X := X) ⟨A, f, x⟩

theorem completed𝒯_onManifold (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒯 ι[A] x = t A x := by
  have h := completed𝒯_map symmetricLaws boundaryGeometry sectors tensorators hT (𝟙 (embedding.{w}.obj d[A])) x
  rwa [barMap_id, extendedMap_id, extendedMap_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply] at h

theorem completed𝒯_boundary (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒵map r[A].hom (𝒯 ι[A] x) = 𝒯̂ A x :=
  (congrArg (𝒵map r[A].hom) (completed𝒯_onManifold symmetricLaws boundaryGeometry sectors tensorators hT A
    x)).trans
    (manifold𝒯_restrict symmetricLaws boundaryGeometry sectors tensorators hT A x)

theorem completed𝒯_natural (f : X ⟶ Y) (x : 𝒵obj X) :
    𝒵map (conjugateMap f) (𝒯 X x) = 𝒯 Y (𝒵map f x) := by
  have hn : (𝒵map (conjugateMap f)).comp (𝒯 X : 𝒵obj X →L⋆[ℂ] 𝒵obj (conjugateObj X)) =
      (𝒯 Y : 𝒵obj Y →L⋆[ℂ] 𝒵obj (conjugateObj Y)).comp (𝒵map f) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (incomingVector_dense sectors cylinders X))
    rintro _ ⟨a, rfl⟩
    change 𝒵map (conjugateMap f) (𝒯 X (incomingVector sectors cylinders X a)) =
      𝒯 Y (𝒵map f (incomingVector sectors cylinders X a))
    rw [← incomingVector_post, completed𝒯_incoming, completed𝒯_incoming]
    change _ = 𝒵map (conjugateMap (a.hom ≫ f)) (t a.manifold a.vec)
    rw [barMap_comp, extendedMap_comp, ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun hn x

end Wormholes.TracePairingData.CBU
