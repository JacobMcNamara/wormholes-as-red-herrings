module

public import Wormholes.BUCompletedAntiunitary
public import Wormholes.BUExtendedAntiunitaryPivots

/-!
# Double conjugation on arbitrary sums and projection images

The geometric double comparison agrees with the square on boundary
vectors. Both maps intertwine every incoming arrow, so they agree on
all states of every object.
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
local notation "r[" A "]" => eqToIso (barObject_embedding symmetricLaws boundaryGeometry partitionFunction
  traceFolds A)

attribute [local irreducible] embedding extendedMap extended𝒯 barMap

variable {X Y : CBU.{w} bordisms partitionFunction traceFolds}

attribute [local irreducible] manifold𝒯

local notation "𝒯" => completed𝒯 symmetricLaws boundaryGeometry sectors tensorators hT
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
attribute [local irreducible] completed𝒯 geometricBarComponent

attribute [local irreducible] barTwiceEmbeddingIso extendedGrade

theorem completed𝒯_square_onManifold (A : Obj) (x : 𝒵obj (embedding.{w}.obj d[A])) :
    𝒯 (conjugateObj ι[A]) (𝒯 ι[A] x) = 𝒵map (daggerComparison ι[A]) x := by
  apply extendedMap_iso_injective sectors (cylinders := cylinders) (barTwiceEmbeddingIso symmetricLaws
    boundaryGeometry partitionFunction traceFolds A)
  refine Eq.trans ?_ (extended𝒯_on_embedding symmetricLaws boundaryGeometry sectors tensorators hT A x).symm
  refine Eq.trans (extendedMap_triangle sectors _ _ _ (barObject_embedding_twice symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)
    (𝒯 (conjugateObj ι[A]) (𝒯 ι[A] x))).symm ?_
  rw [completed𝒯_natural, completed𝒯_boundary, completed𝒯_boundary]

theorem completed𝒯_square (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    𝒯 (conjugateObj X) (𝒯 X x) = 𝒵map (daggerComparison X) x := by
  have he : (𝒯 (conjugateObj X) : 𝒵obj (conjugateObj X) →L⋆[ℂ] 𝒵obj (conjugateObj (conjugateObj X))).comp
      (𝒯 X : 𝒵obj X →L⋆[ℂ] 𝒵obj (conjugateObj X)) = 𝒵map (daggerComparison X) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (incomingVector_dense sectors cylinders X))
    rintro _ ⟨a, rfl⟩
    change 𝒯 (conjugateObj X) (𝒯 X (𝒵map a.hom a.vec)) = 𝒵map (daggerComparison X) (𝒵map a.hom a.vec)
    rw [← completed𝒯_natural, ← completed𝒯_natural, completed𝒯_square_onManifold]
    exact (extendedMap_square sectors _ _ _ _
      (geometricBarSquare_natural symmetricLaws boundaryGeometry.unitorLaws a.hom) a.vec).symm
  exact DFunLike.congr_fun he x

theorem completed𝒯_parity (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    (extendedGrade symmetricLaws boundaryGeometry sectors (conjugateObj X)).parity (𝒯 X x) =
      𝒯 X ((extendedGrade symmetricLaws boundaryGeometry sectors X).parity x) := by
  rw [extendedGrade_apply, extendedGrade_apply, ← completedTwist_bar, completed𝒯_natural]

theorem completed𝒯_symmetric (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    𝒵map (symmetricBarComponent symmetricLaws boundaryGeometry sectors X) x =
      𝒯 (conjugateObj X) (𝒯 X ((extendedGrade symmetricLaws boundaryGeometry sectors X).parity x)) := by
  rw [symmetricBarComponent, extendedMap_comp, ContinuousLinearMap.comp_apply, extendedGrade_apply,
    completed𝒯_square]

theorem completed𝒯_symmetric_iff (X : CBU.{w} bordisms partitionFunction traceFolds) (x : 𝒵obj X) :
    𝒵map (symmetricBarComponent symmetricLaws boundaryGeometry sectors X) x = 𝒯 (conjugateObj X) (𝒯 X x) ↔
      (extendedGrade symmetricLaws boundaryGeometry sectors X).parity x = x := by
  rw [completed𝒯_symmetric]
  exact (𝒯 (conjugateObj X)).injective.eq_iff.trans (𝒯 X).injective.eq_iff

end Wormholes.TracePairingData.CBU
