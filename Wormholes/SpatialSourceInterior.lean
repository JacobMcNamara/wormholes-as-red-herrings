module

public import Wormholes.SpatialSourceExchange

/-!
# Compatibility of conjugation, the ket and disjoint union

Conjugation commutes with disjoint union of the finite families
of connected spatial manifolds. The equations below use that
identification on the boundaries of bordisms. Twice applying the
dagger uses ρ_{B̄^∨} ∘ ρ_B = id_B.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open Filter
open scoped Topology

open CategoryTheory TracePairingData
open Wormholes.Spatial

universe w u v c r a

variable {Component : Type u} [Groupoid.{v} Component]
  {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,r} Closed (Boundary.{w} Component)} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {J : Bordisms.Conjugation cylinders}
  {hermitianData : HermitianData Component} {he : bordisms.empty = empty Component} {hs : bordisms.disj = sum}
  {post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z}
  (hermitianLaws : hermitianData.HermitianLaws) (e : bordisms.bar = (map hermitianData.bar).obj)

local notation "boundaryOps" => hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht J

variable (partialDuality : hermitianData.PartialDuality he hs post (hermitianData.doubleRho e
  hermitianLaws.comm) ht J)
  (E : (hermitianData.ops he hs post (hermitianData.doubleRho e hermitianLaws.comm) ht J).BoundaryGeometry.{a})
    (g : Compatible partialDuality e E)

local notation "hermitianOnBoundaries" => hermitianStructure partialDuality e E g

include E in
theorem simultaneous_transport {A D F secondTarget : Boundary.{w} Component}
    (x : A = F) (y : D = secondTarget) (f : bordisms.Hom A D) (g : bordisms.Hom F secondTarget) (h : HEq f g) :
    (boundaryOps).post (eqToHom y) ((boundaryOps).pre (eqToHom x) f) = g := by
  subst F secondTarget
  change (boundaryOps).post ((boundaryOps).ident D) ((boundaryOps).pre ((boundaryOps).ident A) f) = g
  erw [E.action.pre_ident, E.action.ident]
  exact eq_of_heq h

/-- These hypotheses are on the actual interior operations. The
tensorator and all double and commutation maps are already fixed. -/
structure ConjugationAndKetLaws : Prop where
  monoidal : ∀ {A D F secondTarget} (f : bordisms.Hom A D) (g : bordisms.Hom F secondTarget),
    HEq (bordisms.pair (J.conj f) (J.conj g)) (J.conj (bordisms.pair f g))
  involutive : ∀ {A D} (f : bordisms.Hom A D), HEq f (J.conj (J.conj f))
  dagger : ∀ {A D} (f : bordisms.Hom A D), J.conj (bordisms.dag f) = bordisms.dag (J.conj f)
  composition : ∀ {A} (f g : bordisms.Hom A A), J.conj (bordisms.comp f g) = bordisms.comp (J.conj f) (J.conj g)
  toConjugateKetBoundary : ∀ A D, E.toConjugateKetBoundary A D = (boundaryOps).comp (barSum hermitianData.bar e hs A
    (bordisms.bar D))
    ((boundaryOps).comp ((boundaryOps).pair ((boundaryOps).ident (bordisms.bar A)) ((boundaryOps).double D)) ((boundaryOps).swap D (bordisms.bar A)))
  pair : ∀ {A D F secondTarget} (f : bordisms.Hom A D) (g : bordisms.Hom F secondTarget),
    (boundaryOps).pre ((boundaryOps).unitL bordisms.empty) (bordisms.ketBordism (bordisms.disj A F) (bordisms.disj D secondTarget)
      (bordisms.pair f g)) =
      (boundaryOps).post ((boundaryOps).comp ((boundaryOps).pair ((boundaryOps).ident (bordisms.disj D secondTarget)) (barSum hermitianData.bar e hs A F))
        ((boundaryOps).ketPermutation D (bordisms.bar A) secondTarget (bordisms.bar F))) (bordisms.pair (bordisms.ketBordism A D f)
          (bordisms.ketBordism F secondTarget g))

variable (I : ConjugationAndKetLaws hermitianLaws e E)

def conjugation : E.ConjugationLaws J.conj where
  conjugationTensorator := barSum hermitianData.bar e hs
  monoidal f g := simultaneous_transport hermitianLaws e E _ _ _ _ (I.monoidal f g)
  double := by
    intro A D f
    change (boundaryOps).post (hermitianData.doubleRho e hermitianLaws.comm D) ((boundaryOps).pre (hermitianData.doubleRho e
      hermitianLaws.comm A) f) = _
    rw [hermitianData.doubleRho_eq_id e hermitianLaws.comm hermitianLaws.doubleRho_id,
      hermitianData.doubleRho_eq_id e hermitianLaws.comm hermitianLaws.doubleRho_id]
    exact simultaneous_transport hermitianLaws e E _ _ _ _ (I.involutive f)
  dagger := I.dagger
  toConjugateKetBoundary := I.toConjugateKetBoundary

def ketLaws : (conjugation hermitianLaws e E I).KetLaws where
  iso := barChange hermitianData.bar e
  assoc := barSum_assoc hermitianData.bar e hs
  post := (hermitianOnBoundaries).ketBordism_post
  pre := ketBordism_pre hermitianLaws e partialDuality E g
  pair := I.pair

def bordismIdentities (closure : (boundaryOps).Supertrace)
    (cross : closure.CrossJoining) (cylinderContractions : Bordisms.CylinderContractions E) :
    Bordisms.BordismIdentities E where
  hermitianStructure := hermitianOnBoundaries
  twice := doubleRho_eq_twist_twistAt hermitianLaws e partialDuality E g
  conjugation := conjugation hermitianLaws e E I
  composition := I.composition
  ketLaws := ketLaws hermitianLaws e partialDuality E g I
  closure := closure
  cross := cross
  cylinderContractions := cylinderContractions

end Wormholes.Spatial.Boundary.HermitianData
