module

public import Wormholes.BUConjugationTensorFromKets
public import Wormholes.BUFiniteDoublePath
public import Wormholes.BUCompletedDoublePath
public import Wormholes.BUDoubleTensorParity

/-!
# The tensor equation for double conjugation

First prove the equation on finite-dimensional objects. Testing
against pairs of simple sectors then gives the equation on 𝒞_BU.
In particular it holds on cylinder kets for positive parameters.
This uses equality of the kets in the Hilbert space.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 26000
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

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws


variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "μᵍ" => h.conjugationTensorator
local notation "hμᵍ" => (fun f g => h.monoidal f g)
local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws μᵍ hμᵍ
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws

include b

theorem tensorDoublePath_of_ketLaws (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    tensorDoublePath symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds μᵍ hμᵍ X Y =
      daggerComparison (X ⊠ Y) :=
  tensorDoublePath_of_finite symmetricLaws boundaryGeometry μᵍ hμᵍ
    (fun hx hy => finite_dagger_tensor_raw symmetricLaws boundaryGeometry μᵍ hμᵍ hx hy
      (fun A B => finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h b A B)) X Y

theorem symmetricBarComponent_tensor (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors X ⊠ₘ symmetricBarComponent symmetricLaws
      boundaryGeometry sectors Y) ≫
        (Φ (conjugateObj X) (conjugateObj Y)).hom ≫ conjugateMap (Φ X Y).hom =
          symmetricBarComponent symmetricLaws boundaryGeometry sectors (X ⊠ Y) :=
  symmetricBarComponent_tensor_of_path symmetricLaws boundaryGeometry μᵍ hμᵍ sectors
    (tensorDoublePath_of_ketLaws symmetricLaws boundaryGeometry h b X Y)

theorem doubleTensorCompatible_of_ketLaws (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    DoubleTensorCompatible symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds
      h.conjugationTensorator :=
  (tensorDoublePath_iff_manifolds.{0} symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds
    μᵍ hμᵍ).mp
    (tensorDoublePath_of_ketLaws symmetricLaws boundaryGeometry h b)

theorem doubleTensor_kets_of_ketLaws (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
    (A B : Obj) (t : ℝ) (ht : 0 < t) :
    bordisms.ket partitionFunction (boundaryOps.pre (boundaryOps.double (disjointUnion.obj A B))
      (boundaryOps.post (doubleTensorPost h.conjugationTensorator A B) (cylinders.cyl (disjointUnion.obj A
        B) t))) =
    bordisms.ket partitionFunction (symmetricLaws.glue.conj (boundaryOps.pre (h.conjugationTensorator A B)
      (cylinders.cyl (disjointUnion.obj (kets.bar A) (kets.bar B)) t))) :=
  (tensorDoublePath_iff_kets.{0} symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds μᵍ
    hμᵍ).mp
    (tensorDoublePath_of_ketLaws symmetricLaws boundaryGeometry h b) A B t ht

end Wormholes.TracePairingData.CBU
