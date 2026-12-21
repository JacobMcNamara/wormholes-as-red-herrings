module

public import Wormholes.SpatialOutwardBordismOps
public import Wormholes.SpatialSourceInterior

/-!
# Changing boundary identifications and applying partial duality

For N : A ⟶ B, postcomposition changes the identification of B.
The action on A obtained from the dagger agrees with changing the
identification of A^∨ in B ⊔ A^∨. This proves compatibility with
partial duality (3.10).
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


variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]
local notation "t" => Union.tensor unionData hermitianData

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

def post {X A B : Boundary.{w} Component} (v : Boundary.ComponentwiseIso A B)
    (x : gluing.bordisms.Hom X A) : gluing.bordisms.Hom X B := relabelOutgoing hermitianData v x

def ops : BoundaryOps (K.ketBordisms ht (gluing.conjugation K hc)) :=
  hermitianData.ops rfl rfl gluing.post (hermitianData.doubleRho rfl hermitianLaws.comm) ht
    (gluing.conjugation K hc)

local notation "boundaryOperations" => gluing.ops K ht hc

theorem pre_eq (u : A ⟶ U) (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    (boundaryOperations).pre u f = relabelIncoming hermitianData u f :=
  incoming_via_dagger hermitianData hermitianLaws regionConjugation u f

theorem simultaneous_eq (u : A ⟶ U) (v : B ⟶ V) (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    (boundaryOperations).post v ((boundaryOperations).pre u f) = change hermitianData u v f := by
  rw [pre_eq]
  exact outgoing_incoming hermitianData u v f

def action : (boundaryOperations).BoundaryAction where
  inv {A B} u := Groupoid.inv (show A ⟶ B from u)
  inv_comp {A B} u := Groupoid.comp_inv (show A ⟶ B from u)
  comp_inv {A B} u := Groupoid.inv_comp (show A ⟶ B from u)
  ident := outgoing_id hermitianData
  comp u v x := (outgoing_comp hermitianData v u x).symm
  pair u v x y := (unionData.tensor_outgoing hermitianData u v x y).symm
  post_comp := gluing.outgoing
  comp_relabel := by
    intro A B X Y u f g
    erw [gluing.pre_eq K ht hc]
    exact gluing.comp_relabel u f g

def partialDuality : hermitianData.PartialDuality (bordisms := gluing.bordisms) rfl rfl gluing.post
    (hermitianData.doubleRho rfl hermitianLaws.comm)
    ht (gluing.conjugation K hc) where
  reverse {A B} := reverse hermitianData A B
  dualizeInput := dualizeInput hermitianData
  outgoing := dualizeInput_outgoing hermitianData
  incoming := by
    intro A B U u f
    change dualizeInput hermitianData U B ((boundaryOperations).pre u f) = _
    erw [pre_eq]
    exact dualizeInput_incoming hermitianData u f
  dualizeInput_reverse := dualizeInput_reverse hermitianData

def closure : (boundaryOperations).Supertrace where
  str := gluing.str
  trace_eq_supertrace_twist _ := rfl

theorem cross_joining : (gluing.closure K ht hc).CrossJoining := by
  intro A f g
  change gluing.str ((boundaryOperations).pre (Boundary.swap A A) (t f g)) = _
  rw [pre_eq]
  exact gluing.cross f g

end BordismGluing

end Wormholes.Spatial.Germ.Outward
