module

public import Wormholes.SpatialContractionImplication
public import Wormholes.KetCylinderDisjointUnion

/-!
# The cylinder contraction for small positive r

Take the disjoint union of the ket bordism of C_A(r) and C_A(2r).
Reverse the order of the three outputs, insert the twist on the
middle component and glue to the adjoint. It suffices to identify
the resulting bordism with C_A(6r) for arbitrarily small r > 0.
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
local notation "emptyBoundary" => Boundary.empty Component
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
local notation "t" => Union.tensor unionData hermitianData

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)

variable (K : gluing.bordisms.Cylinders)

def three (A : Boundary.{w} Component) (r : ℝ) :
    BordismIsoClass boundaryFunctor hermitianData A ((A.sum (conjugateBoundary A)).sum A) :=
  relabelIncoming hermitianData (Groupoid.inv (show A ⟶ (emptyBoundary).sum A from Boundary.unitL A))
    (t (ketBordism hermitianData A A (K.cyl A r)) (K.cyl A (r+r)))

def reverseThree (hermitianData : Boundary.HermitianData Component) (A : Boundary.{w} Component) :
    (A.sum ((Boundary.map hermitianData.bar).obj A)).sum A ⟶
      (A.sum ((Boundary.map hermitianData.bar).obj A)).sum A :=
  let B := (Boundary.map hermitianData.bar).obj A
  Boundary.comp (Boundary.reassoc A B A)
    (Boundary.comp (Boundary.pair (Boundary.ident A)
      (Boundary.comp (Boundary.swap A B)
        (Boundary.pair (Boundary.ident A) (Boundary.twist hermitianData.twistIso B))))
      (Boundary.swap (A.sum B) A))

def six (A : Boundary.{w} Component) (r : ℝ) : BordismIsoClass boundaryFunctor hermitianData A A :=
  gluing.compose (adjointBordism (gluing.three K A r)) (relabelOutgoing hermitianData (reverseThree
    hermitianData A) (gluing.three K A r))

/-- For each A and arbitrarily small r > 0 the contraction of
two copies of |C_A(r)⟩_Bord ⊔ C_A(2r) gives C_A(6r). -/
def ShortCylinderContraction : Prop :=
  ∀ (A : Boundary.{w} Component) (ε : ℝ), 0 < ε →
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ gluing.six K A r = K.cyl A (6*r)

variable [TopologicalSpace Closed] (ht : K.Thermal) (hc : gluing.Stable K)
  (h : gluing.Coherent)
local notation "geometryOfBoundaries" => gluing.geometry K ht hc h

include h in
theorem three_eq (A : Boundary.{w} Component) (r : ℝ) (hr : 0 < r) :
    (gluing.ops K ht hc).insertLeft A (K.cyl A r) (K.cyl A r) (K.cyl A r) =
      gluing.three K A r := by
  refine ((geometryOfBoundaries).insertion_cylinder A r hr).trans ?_
  exact gluing.pre_eq K ht hc _ _

theorem six_eq (A : Boundary.{w} Component) (r : ℝ) (hr : 0 < r) :
    (geometryOfBoundaries).contractCylinders A r r r = gluing.six K A r := by
  let x := (gluing.ops K ht hc).insertLeft A (K.cyl A r) (K.cyl A r) (K.cyl A r)
  change gluing.compose (adjointBordism x) (relabelOutgoing hermitianData (reverseThree hermitianData A) x) = _
  rw [show x = gluing.three K A r from gluing.three_eq K ht hc h A r hr]
  rfl

theorem local_iff_tests : gluing.ShortCylinderContraction K ↔ Bordisms.CylinderContractions (gluing.geometry
    K ht hc h) := by
  rw [gluing.tests_iff K ht hc h]
  refine forall_congr' fun A => ?_
  rw [← (geometryOfBoundaries).short_iff_test]
  refine forall_congr' fun ε => imp_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun hr => ?_
  rw [show (geometryOfBoundaries).contractCylinders A r r r = gluing.six K A r from gluing.six_eq K ht hc h
    A r hr]
  rfl

end BordismGluing

end Wormholes.Spatial.Germ.Outward
