module

public import Wormholes.SpatialOutwardGluing
public import Wormholes.SpatialOutwardDaggerTensor
public import Wormholes.BordismCollars

/-!
# The bordism operations on isomorphism classes

Present A ⟶ B by an outgoing boundary B ⊔ A^∨ as in (3.10).
Use the gluing operation for composition, the dagger of (3.17),
and the trace tr_Bord(N) = str_Bord(θ_A ∘ N). The set of closed
bordisms is identified with the given type `Closed`.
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

def bordisms : Bordisms Closed (Boundary.{w} Component) where
  Hom := BordismIsoClass boundaryFunctor hermitianData
  empty := Boundary.empty Component
  disj := Boundary.sum
  bar := (Boundary.map hermitianData.bar).obj
  comp := gluing.compose
  dag := dagger hermitianData hermitianLaws regionConjugation
  pair := unionData.tensor hermitianData
  ketBordism := ketBordism hermitianData
  closed := gluing.closed
  bordismTrace := gluing.ordinaryTrace
  assoc := gluing.assoc
  invol := dagger_involutive hermitianData hermitianLaws regionConjugation
  reverse := gluing.reflection
  closed_comp := gluing.closed_compose
  closed_dag := gluing.closed_dag
  unit_in := gluing.empty_compose
  interchange := gluing.interchange
  dag_pair := dagger_tensor hermitianData hermitianLaws regionConjugation unionData
    gluing.conjugationDisjointUnion
  bordismTrace_empty := gluing.ordinaryTrace_empty
  bordismTrace_pair := gluing.ordinaryTrace_pair
  cyclic := gluing.ordinaryTrace_cyclic
  ketBordism_pairing := gluing.ketBordism_pairing

variable (K : gluing.bordisms.Cylinders)

def Stable : Prop :=
  ∀ A s hs, bar hermitianData hermitianLaws regionConjugation (K.atTime A s hs) =
    K.atTime (conjugateBoundary A) s hs

def conjugation (hc : gluing.Stable K) : Bordisms.Conjugation K where
  conj := bar hermitianData hermitianLaws regionConjugation
  cylinder := hc
  natural := gluing.ketBordism_comp

theorem bar_compose (f : BordismIsoClass boundaryFunctor hermitianData B U)
    (g : BordismIsoClass boundaryFunctor hermitianData A B) :
    bar hermitianData hermitianLaws regionConjugation (gluing.bordisms.comp f g) = gluing.bordisms.comp
      (bar hermitianData hermitianLaws regionConjugation f) (bar hermitianData hermitianLaws regionConjugation
      g) :=
  gluing.conjugate f g

theorem adjoint_bar (f : BordismIsoClass boundaryFunctor hermitianData A B) :
    bar hermitianData hermitianLaws regionConjugation (gluing.bordisms.dag f) = gluing.bordisms.dag
      (bar hermitianData hermitianLaws regionConjugation f) :=
  bar_dagger hermitianData hermitianLaws regionConjugation gluing.twistExtension f

end BordismGluing

end Wormholes.Spatial.Germ.Outward
