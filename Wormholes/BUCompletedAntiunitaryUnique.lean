module

public import Wormholes.BUCompletedAntiunitary
public import Wormholes.BUTFDDetermination
public import Wormholes.BUExtendedSquare

/-!
# Uniqueness of the extension from (5.13) at one β > 0

Fix the tensor product. For any natural antiunitary family on the
completed category, the TFD coefficients at one inverse temperature β > 0 on
the geometric boundaries determine every component.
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

attribute [local irreducible] embedding extendedMap extended𝒯 barMap

variable {X Y : CBU.{w} bordisms partitionFunction traceFolds}

attribute [local irreducible] manifold𝒯

local notation "𝒯" => completed𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
attribute [local irreducible] completed𝒯 geometricBarComponent

attribute [local irreducible] barObject cylinderVector restrictedPair

theorem completed𝒯_unique
    (L : ∀ X : CBU.{w} bordisms partitionFunction traceFolds, 𝒵obj X ≃ₗᵢ⋆[ℂ] 𝒵obj (conjugateObj X))
    (hn : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ Y) (x : 𝒵obj X),
      𝒵map (conjugateMap f) (L X x) = L Y (𝒵map f x))
    (hb : ∀ A (x : 𝒵obj (embedding.{w}.obj d[A])), 𝒵map r[A].hom (L ι[A] x) = 𝒯̂ A x) :
    L = completed𝒯.{w} symmetricLaws boundaryGeometry sectors tensorators hT := by
  have he (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) : L ι[A] x = 𝒯 ι[A] x :=
    (extendedMap_iso_injective sectors (cylinders := cylinders) r[A]) ((hb A x).trans
      (completed𝒯_boundary symmetricLaws boundaryGeometry sectors tensorators hT A x).symm)
  funext X
  have h : (L X : 𝒵obj X →L⋆[ℂ] 𝒵obj (conjugateObj X)) = (𝒯 X : 𝒵obj X →L⋆[ℂ] 𝒵obj (conjugateObj X)) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (incomingVector_dense sectors cylinders X))
    rintro _ ⟨a, rfl⟩
    change L X (𝒵map a.hom a.vec) = 𝒯 X (𝒵map a.hom a.vec)
    rw [← hn, he, completed𝒯_natural]
  exact LinearIsometryEquiv.ext (fun x => DFunLike.congr_fun h x)

local notation "π₀" => restrictedPair symmetricLaws sectors tensorators

theorem completed𝒯_TFD_iff (β : ℝ) (hβ : 0 < β)
    (L : ∀ X : CBU.{w} bordisms partitionFunction traceFolds, 𝒵obj X ≃ₗᵢ⋆[ℂ] 𝒵obj (conjugateObj X))
    (hn : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ Y) (x : 𝒵obj X),
      𝒵map (conjugateMap f) (L X x) = L Y (𝒵map f x)) :
    (∀ A : Obj, ∀ x y : 𝒵obj (embedding.{w}.obj d[A]),
      inner ℂ ((π₀ A (kets.bar A)).pure y (𝒵map r[A].hom (L ι[A] x)))
        (cylinderVector sectors spatial cylinders kets A (β / 2)) =
      inner ℂ y (𝒵map (embedding.map (vNOfBordism partitionFunction traceFolds (cylinders.cyl A (β / 2)))) x)) ↔
    L = completed𝒯.{w} symmetricLaws boundaryGeometry sectors tensorators hT := by
  constructor
  · intro hc
    refine completed𝒯_unique symmetricLaws boundaryGeometry sectors tensorators hT L hn ?_
    intro A x
    let J := (L ι[A]).trans (extendedUnitary sectors cylinders r[A]
      (barObject_embedding_unitary symmetricLaws boundaryGeometry partitionFunction traceFolds A))
    have hu : J = 𝒯̂ A := (π₀ A (kets.bar A)).tfd_unique_at J (𝒯̂ A)
      (𝒵map (embedding.map (vNOfBordism partitionFunction traceFolds (cylinders.cyl A (β / 2)))))
      (cylinderVector sectors spatial cylinders kets A (β / 2)) (extendedCylinder_injective sectors spatial A _
        (half_pos hβ))
      (hc A) (extended𝒯_coefficient symmetricLaws boundaryGeometry sectors tensorators hT A _ (half_pos hβ))
    exact DFunLike.congr_fun hu x
  · intro h A x y
    rw [h, completed𝒯_boundary]
    exact extended𝒯_coefficient symmetricLaws boundaryGeometry sectors tensorators hT A _ (half_pos hβ) x y

end Wormholes.TracePairingData.CBU
