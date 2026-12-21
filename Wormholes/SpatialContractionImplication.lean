module

public import Wormholes.SpatialOutwardInsertion
public import Wormholes.SpatialOutwardCycle
public import Wormholes.GeometricContractionTransfer

/-!
# One of the two cylinder contractions suffices

Interchanging the components of a ket bordism and then permuting
the three outputs relates the contractions at conjugate boundaries.
The two reversals differ by twists on both outputs of a preparation.
Naturality across the adjoint removes this pair of twists.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_trans pair_id pair_comp swap_trans swap_square
  appendEmpty appendEmpty_natural map_empty map_sum map_involutive_obj)
universe w u v i j

variable {Component : Type u} [Groupoid.{v} Component] {RegionIndex : Type i} [Groupoid.{j} RegionIndex]
  {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}
  {A B U V X Y : Boundary.{w} Component}

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

variable (h : gluing.Coherent)
local notation "geometryOfBoundaries" => gluing.geometry K ht hc h

theorem tests_iff :
    Bordisms.CylinderContractions (gluing.geometry K ht hc h) ↔
      ∀ A, ((geometryOfBoundaries).leftContraction A).CylinderIdentity := by
  constructor
  · exact fun T => T.left
  · intro T
    refine ⟨T, fun J A => ?_⟩
    exact (geometryOfBoundaries).right_cylinderIdentity_of_left A J (gluing.cycle K ht hc A)
      (gluing.cycle_reverse K ht hc A)
      (gluing.cycle_insert K ht hc h A) (T (conjugateBoundary A))

end BordismGluing

end Wormholes.Spatial.Germ.Outward
