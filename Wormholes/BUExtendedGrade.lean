module

public import Wormholes.BUExtendedFunctor
public import Wormholes.BUCompletedTwistBoundary
public import Wormholes.Grading

/-!
# Fermion parity on the extended Hilbert spaces (9.10)

The twist θ acts by a self-adjoint involution. Every morphism of
𝒞_BU preserves this grading. On the Hilbert space of a spatial
manifold B, fermion parity acts by θ̂_B.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 85000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "θ" => completedTwist symmetricLaws boundaryGeometry sectors
local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders

section

open InnerProductSpace

def gradeOfOperator {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T : K →L[ℂ] K) (h : T.adjoint = T)
    (hs : T.comp T = ContinuousLinearMap.id ℂ K) : Grading K :=
  have he : Function.Involutive T := fun x => DFunLike.congr_fun hs x
  { parity :=
      { toFun := T
        invFun := T
        left_inv := he
        right_inv := he
        map_add' := map_add T
        map_smul' := T.map_smul
        norm_map' := fun x => by
          change ‖T x‖ = ‖x‖
          rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
            h, he x, ← norm_eq_sqrt_re_inner] }
    involutive := he }

end

attribute [local irreducible] CBU.instCategory extendedMap completedTwist

def extendedGrade (X : CBU.{w} bordisms partitionFunction traceFolds) : Grading (𝒵obj X) :=
  gradeOfOperator (𝒵map (θ X))
    ((extendedMap_dagger sectors cylinders (θ X)).symm.trans
      (congrArg (extendedMap sectors cylinders) (completedTwist_self symmetricLaws boundaryGeometry sectors X)))
    ((extendedMap_comp sectors cylinders (θ X) (θ X)).symm.trans
      ((congrArg (extendedMap sectors cylinders) (completedTwist_square symmetricLaws boundaryGeometry sectors
        X)).trans
        (extendedMap_id sectors cylinders X)))

theorem extendedGrade_apply (x : 𝒵obj X) :
    (extendedGrade symmetricLaws boundaryGeometry sectors X).parity x = 𝒵map (θ X) x := rfl

theorem extendedGrade_natural (f : X ⟶ Y) (x : 𝒵obj X) :
    (extendedGrade symmetricLaws boundaryGeometry sectors Y).parity (𝒵map f x) =
      𝒵map f ((extendedGrade symmetricLaws boundaryGeometry sectors X).parity x) := by
  have h := congrArg (extendedMap sectors cylinders) (completedTwist_natural symmetricLaws boundaryGeometry
    sectors f)
  rw [extendedMap_comp, extendedMap_comp] at h
  exact DFunLike.congr_fun h x

theorem extendedGrade_embedding (A : Obj)
    (x : 𝒵obj (embedding.{w}.obj (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds))) :
    (extendedGrade symmetricLaws boundaryGeometry sectors _).parity x =
      𝒵map (embedding.map (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue
        traceFolds (boundaryOps.twist A))) x := by
  rw [extendedGrade_apply, completedTwist_embedding symmetricLaws boundaryGeometry sectors A]

attribute [local semireducible] CBU.instCategory completedTwist

theorem extendedGrade_coord (x : 𝒵obj X) (d : sectors.SectorFiberIndex cylinders) :
    (extendedGrade symmetricLaws boundaryGeometry sectors X).parity x d =
      symmetricLaws.parityOf boundaryGeometry.twistLaws (sectors.rep d.1) (sectors.minimal d.1) • x d := by
  rw [extendedGrade_apply, extendedMap_apply, completedTwist, sectorMap_blockSign]
  rfl

end Wormholes.TracePairingData.CBU
