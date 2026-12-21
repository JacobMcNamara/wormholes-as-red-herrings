module

public import Wormholes.SpatialOutwardAction
public import Wormholes.SpatialOutwardUnit
public import Wormholes.SpatialOutwardAssociator

/-!
# Boundary isomorphisms and the identities for bordisms

`Coherent` gives the symmetry, associativity and left unit law
for disjoint union. Use them to construct the boundary operations
and to prove compatibility of conjugation, the dagger, the twist
and ket bordisms.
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

local notation "ρ" => hermitianData.rhoAt rfl
local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)

variable {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
  (Boundary.map hermitianData.bar)}

universe c
variable {unionData : Union boundaryFunctor} {Closed : Type c} [Star Closed] [CommMonoid Closed]

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)
variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

local notation "boundaryOperations" => gluing.ops K ht hc

structure Coherent : Prop where
  symmetric : unionData.Symmetric
  associative : unionData.Associative
  empty : unionData.UnitLeft hermitianData (gluing.closed.symm 1)

variable (h : gluing.Coherent)

def geometry : (boundaryOperations).BoundaryGeometry.{max w u v} where
  action := gluing.action K ht hc
  carrier := Boundary.componentIsoAction (K.ketBordisms ht (gluing.conjugation K hc)) rfl rfl gluing.post
    hermitianData.twistIso
    (hermitianData.doubleRho rfl hermitianLaws.comm)
  twist_invol := (hermitianData.family_laws hermitianLaws).square
  twist_pair := Boundary.twist_pair hermitianData.twistIso
  twist := by
    intro A B x
    erw [gluing.simultaneous_eq K ht hc]
    exact simultaneous hermitianData hermitianLaws gluing.twistExtension x
  swap := by
    intro A B X Y f g
    erw [gluing.simultaneous_eq K ht hc]
    exact unionData.tensor_swap hermitianData h.symmetric f g
  assoc := by
    intro A B X Y U V f g x
    erw [gluing.simultaneous_eq K ht hc]
    exact unionData.tensor_assoc hermitianData h.associative f g x
  left := by
    intro A B f
    erw [gluing.simultaneous_eq K ht hc]
    exact unionData.tensor_left hermitianData h.empty f
  right := by
    intro A B f
    erw [gluing.simultaneous_eq K ht hc]
    exact unionData.tensor_right hermitianData h.empty h.symmetric f
  toConjugateKetBoundary A RegionIndex := (boundaryOperations).comp (Boundary.barSum hermitianData.bar rfl
    rfl A (conjugateBoundary RegionIndex))
    ((boundaryOperations).comp ((boundaryOperations).pair ((boundaryOperations).ident (conjugateBoundary A))
      ((boundaryOperations).double RegionIndex)) ((boundaryOperations).swap RegionIndex (conjugateBoundary A)))

theorem compatible : Boundary.HermitianData.Compatible (gluing.partialDuality K ht hc) rfl
    (gluing.geometry K ht hc h) where
  dagger := by
    intro A B f
    change dagger hermitianData hermitianLaws regionConjugation f = relabelOutgoing hermitianData (Groupoid.inv
      (ρ A))
      ((boundaryOperations).pre (Groupoid.inv (ρ B)) (reverse hermitianData (conjugateBoundary A)
        (conjugateBoundary B) (bar hermitianData hermitianLaws regionConjugation f)))
    rw [gluing.pre_eq, outgoing_incoming]
    rfl
  ket := by
    intro A B f
    change ketBordism hermitianData A B f = relabelOutgoing hermitianData (paired (𝟙 B)
      (Groupoid.inv (hermitianData.eta (conjugateBoundary A))))
      (dualizeInput hermitianData (hermitianData.dual (conjugateBoundary A)) B ((boundaryOperations).pre
        (ρ A) f))
    erw [gluing.pre_eq]
    have hi : Groupoid.inv (hermitianData.eta (conjugateBoundary A)) = eqToHom (hermitianData.dual_sq
      (conjugateBoundary A)) := by
      apply (cancel_epi (hermitianData.eta (conjugateBoundary A))).mp
      rw [Groupoid.comp_inv, Boundary.HermitianData.eta, eqToHom_trans]
      rfl
    erw [hi]
    exact ketBordism_eq hermitianData f

theorem conjugationAndKetLaws : Boundary.HermitianData.ConjugationAndKetLaws hermitianLaws rfl
    (gluing.geometry K ht hc h) where
  monoidal := bar_tensor_heq hermitianData hermitianLaws regionConjugation unionData
    gluing.conjugationDisjointUnion
  involutive f := (bar_bar_heq hermitianData hermitianLaws regionConjugation f).symm
  dagger := bar_dagger hermitianData hermitianLaws regionConjugation gluing.twistExtension
  composition := gluing.conjugate
  toConjugateKetBoundary _ _ := rfl
  pair := by
    intro A B X Y f g
    erw [gluing.pre_eq K ht hc]
    exact ketBordism_pair hermitianData unionData f g

def bordismIdentities (cylinderContractions : Bordisms.CylinderContractions (gluing.geometry K ht hc h)) :
    Bordisms.BordismIdentities (gluing.geometry K ht hc h) :=
  Boundary.HermitianData.bordismIdentities hermitianLaws rfl (gluing.partialDuality K ht hc)
    (gluing.geometry K ht hc h) (gluing.compatible K ht hc h) (gluing.conjugationAndKetLaws K ht hc h)
    (gluing.closure K ht hc) (gluing.cross_joining K ht hc) cylinderContractions

end BordismGluing

end Wormholes.Spatial.Germ.Outward
