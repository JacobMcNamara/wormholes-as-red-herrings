module

public import Wormholes.BUExtendedGrade
public import Wormholes.BUFiberDimension
public import Wormholes.BUParityProjectors
public import Wormholes.FusionParity

/-!
# Grading of the sector fibers and the canonical projections

The entire fiber over a simple object has the geometric sector sign.
On an arbitrary object both projections come from the two spectral
projections in the baby universe category.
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

attribute [local irreducible] extendedMap completedTwist

theorem extendedGrade_sector (i : sectors.Index) (x : 𝒵obj (sector.{w} sectors i)) :
    (extendedGrade symmetricLaws boundaryGeometry sectors _).parity x =
      symmetricLaws.sign boundaryGeometry.twistLaws sectors i • x := by
  apply lp.ext
  funext d
  rw [extendedGrade_coord, lp.coeFn_smul, Pi.smul_apply]
  by_cases h : d.1 = i
  · have hs := congrArg (symmetricLaws.sign boundaryGeometry.twistLaws sectors) h
    exact congrArg (fun c : ℂ => c • x d) hs
  · exact (blockOffDiagonal sectors cylinders h).elim _ _

theorem extendedSectorEquiv_grade (i : sectors.Index) (v : EuclideanSpace ℂ (Fin (sectors.d cylinders i))) :
    (extendedGrade symmetricLaws boundaryGeometry sectors _).parity (extendedSectorEquiv.{w} sectors cylinders
      i v) =
      extendedSectorEquiv sectors cylinders i (symmetricLaws.sign boundaryGeometry.twistLaws sectors i • v) := by
  rw [map_smul, extendedGrade_sector]

theorem extendedGrade_even (X : CBU.{w} bordisms partitionFunction traceFolds) :
    𝒵map (evenPart θ X) = (extendedGrade symmetricLaws boundaryGeometry sectors X).component false := by
  rw [evenPart, extendedMap_smul, extendedMap_add, extendedMap_id]
  rfl

theorem extendedGrade_odd (X : CBU.{w} bordisms partitionFunction traceFolds) :
    𝒵map (oddPart θ X) = (extendedGrade symmetricLaws boundaryGeometry sectors X).component true := by
  have hs : 𝒵map (𝟙 X - θ X) = 𝒵map (𝟙 X) - 𝒵map (θ X) :=
    (extendedHom sectors cylinders X X).map_sub _ _
  rw [oddPart, extendedMap_smul, hs, extendedMap_id]
  rfl

end Wormholes.TracePairingData.CBU
