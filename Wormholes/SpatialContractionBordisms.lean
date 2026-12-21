module

public import Wormholes.SpatialShortCylinderContraction

/-!
# The cylinder contraction as an identity for arbitrary bordisms

Prove the contraction identity for arbitrary endomorphisms, then
specialize to short cylinders. The general identity can be used
across unitary isomorphisms of spatial manifolds even when these
do not preserve the chosen time translations.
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
local notation "adjointBordism" => dagger hermitianData hermitianLaws regionConjugation
local notation "t" => Union.tensor unionData hermitianData

namespace BordismGluing

open TracePairingData
variable (gluing : BordismGluing hermitianData hermitianLaws regionConjugation unionData Closed)

theorem incoming (u : A ⟶ U) (f : BordismIsoClass boundaryFunctor hermitianData B X)
    (g : BordismIsoClass boundaryFunctor hermitianData A B) :
    gluing.compose f (relabelIncoming hermitianData u g) = relabelIncoming hermitianData u (gluing.compose
      f g) := by
  have hi (x : BordismIsoClass boundaryFunctor hermitianData A B) : adjointBordism (relabelIncoming
    hermitianData u x) = relabelOutgoing hermitianData u (adjointBordism x) := by
    rw [incoming_as_change, dagger_change, outgoing_as_change]
  apply_fun dagger hermitianData hermitianLaws regionConjugation
  · rw [gluing.reflection, hi, gluing.outgoing, ← gluing.reflection, incoming_as_change, dagger_change,
      outgoing_as_change]
  · exact Function.LeftInverse.injective (f := dagger hermitianData hermitianLaws regionConjugation)
      (g := dagger hermitianData hermitianLaws regionConjugation)
        (dagger_involutive hermitianData hermitianLaws regionConjugation)

theorem compose_change (u : A ⟶ U) (v : B ⟶ V) {Y' : Boundary.{w} Component} (w : Y ⟶ Y')
    (f : BordismIsoClass boundaryFunctor hermitianData B Y) (g : BordismIsoClass boundaryFunctor hermitianData
      A B) :
    gluing.compose (change hermitianData v w f) (change hermitianData u v g) = change hermitianData u w
      (gluing.compose f g) := by
  rw [← outgoing_incoming, ← incoming_outgoing hermitianData u, gluing.outgoing, gluing.incoming,
    gluing.comp_relabel, outgoing_incoming]

def inserted (f a : BordismIsoClass boundaryFunctor hermitianData A A) : BordismIsoClass boundaryFunctor
    hermitianData A ((A.sum (conjugateBoundary A)).sum A) :=
  gluing.compose (t (ketBordism hermitianData A A f) a) (relabelOutgoing hermitianData (Boundary.unitL A) a)

def loopAt (f a : BordismIsoClass boundaryFunctor hermitianData A A) : BordismIsoClass boundaryFunctor
    hermitianData A A :=
  gluing.compose (adjointBordism (gluing.inserted f a)) (relabelOutgoing hermitianData (reverseThree
    hermitianData A) (gluing.inserted f a))

def straight (f a : BordismIsoClass boundaryFunctor hermitianData A A) : BordismIsoClass boundaryFunctor
    hermitianData A A :=
  gluing.compose (adjointBordism (gluing.compose a a)) (gluing.compose (gluing.compose f (adjointBordism f))
    (gluing.compose a a))

def LoopLaw (A : Boundary.{w} Component) : Prop :=
  ∀ f a : BordismIsoClass boundaryFunctor hermitianData A A, gluing.loopAt f a = gluing.straight f a

theorem straight_change (u : A ⟶ B) (f a : BordismIsoClass boundaryFunctor hermitianData A A) :
    gluing.straight (change hermitianData u u f) (change hermitianData u u a) = change hermitianData u u
      (gluing.straight f a) := by
  simp only [straight, dagger_change, gluing.compose_change]

variable [TopologicalSpace Closed] (K : gluing.bordisms.Cylinders) (ht : K.Thermal) (hc : gluing.Stable K)

variable (h : gluing.Coherent)
local notation "geometryOfBoundaries" => gluing.geometry K ht hc h

theorem cylinderIdentity_iff_loops : ((geometryOfBoundaries).leftContraction A).CylinderIdentity ↔
    gluing.LoopLaw A := by
  constructor
  · intro ht' f a
    exact ((geometryOfBoundaries).leftContraction A).of_cylinderIdentity (geometryOfBoundaries) ht' f f a a a a
  · intro h' s v hs hv
    let R₀ := K.collars ht
    let D₀ := (geometryOfBoundaries).leftContraction A
    have hh : D₀.Contracts (R₀.cyl A s) (R₀.cyl A s) (R₀.cyl A v) (R₀.cyl A v)
        (R₀.cyl A v) (R₀.cyl A v) := h' _ _
    rw [BoundaryOps.CollarContraction.Contracts, D₀.cyl _ hs, R₀.self _ _ hs,
      ← R₀.add _ _ _ hv hv, R₀.self _ _ (add_pos hv hv), ← R₀.add _ _ _ hs hs,
      ← R₀.add _ _ _ (add_pos hs hs) (add_pos hv hv),
      ← R₀.add _ _ _ (add_pos hv hv) (add_pos (add_pos hs hs) (add_pos hv hv))] at hh
    exact hh

end BordismGluing

end Wormholes.Spatial.Germ.Outward
