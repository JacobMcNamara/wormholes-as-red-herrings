module

public import Wormholes.BUCylinderSquare
public import Wormholes.GeometricDoubleRhoAction

/-!
# The square of 𝒯̂ from ρ_{Ā^∨} ∘ ρ_A

The twist in the exchange of ket outputs cancels the twist in the
inverse-dual formula for ρ. This computes the square of 𝒯̂ for
both a given QFT and the reconstructed QFT. In the Pin⁺ convention
ρ_{Ā^∨} ∘ ρ_A = id_A, giving 𝒯̂_Ā 𝒯̂_A = 1. The proof needs no
faithfulness assumption on the action of boundary isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

universe u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)


open TracePairingData.CBU
universe h w

variable (Y : Diagrams boundaryGeometry)
  (commute : ∀ X, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual X)) (hermitianStructure.dual
    (bordisms.bar X)))
  (hθ : hermitianStructure.doubleRho commute A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
    (boundaryOps.twist A))

include hθ in
theorem inverseDualCompRho_from_doubleRho : hermitianStructure.inverseDualCompRho A = boundaryOps.comp
    (hermitianStructure.doubleRho commute A) (boundaryOps.twist A) := by
  rw [hθ, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol, boundaryGeometry.carrier.comp_ident]

include Y hθ in
theorem post_doubleRho {X : Obj} (v : bordisms.Hom X A) :
    boundaryOps.post (boundaryOps.double A) v = boundaryOps.post (hermitianStructure.doubleRho commute A) v := by
  erw [hθ, boundaryGeometry.action.comp, ← hermitianStructure.post_double_twist
    Y, ← boundaryGeometry.action.comp,
    boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol, boundaryGeometry.carrier.comp_ident]

variable {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

theorem map_identityAlong {X X' : Obj} (e : X = X') (x : 𝒵.evolution.stateSpace X) :
    HEq (𝒵.map (identityAlong boundaryOps e) x) x := by
  subst X'
  exact heq_of_eq (𝒵.ident X x)

include Y hθ

theorem 𝒯_square_doubleRho (x : 𝒵.evolution.stateSpace A) :
    Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x) = 𝒵.map (hermitianStructure.doubleRho commute A) x := by
  have hsq : Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x) = 𝒵.map (boundaryOps.double A) x :=
    𝒵.𝒯_square Y.laws.toGluingIdentities boundaryGeometry.twistLaws A x
  erw [hsq, hθ, 𝒵.comp, ← hermitianStructure.map_double_twist Y, ← 𝒵.comp (boundaryOps.twist A)
    (boundaryOps.twist A),
    boundaryGeometry.twist_invol, 𝒵.ident]

theorem 𝒯_square_eq_id_of_doubleRho (e : A = bordisms.bar (bordisms.bar A))
    (hr : hermitianStructure.doubleRho commute A = identityAlong boundaryOps e) (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) x := by
  rw [hermitianStructure.𝒯_square_doubleRho A Y commute hθ 𝒵 x, hr]
  exact map_identityAlong 𝒵 e x

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
    (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
      boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯 extendedMap

local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem extended𝒯_square_doubleRho :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)),
      𝒯̂ (bordisms.bar A) (𝒯̂ A x) = extendedMap sectors (cylinders.collars ht)
        (CBU.embedding.map (Y.laws.ketBoundaryIsos.postArrow partitionFunction Y.laws.glue traceFolds
          (hermitianStructure.doubleRho commute A))) x := by
  refine (extended𝒯_square_eq_iff.{w} Y.laws boundaryGeometry sectors T hT A (hermitianStructure.doubleRho
    commute A)).2 ?_
  intro s _
  exact congrArg (bordisms.tracePairingData.ket partitionFunction) (hermitianStructure.post_doubleRho A Y
    commute hθ (cylinders.cyl A s))

theorem extended𝒯_square_eq_id_of_doubleRho (e : A = bordisms.bar (bordisms.bar A))
    (hr : hermitianStructure.doubleRho commute A = identityAlong boundaryOps e) :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x := by
  refine hermitianStructure.extended𝒯_square_eq_id_of_post_twist.{w} Y Y.laws sectors T hT A e ?_
  intro s _
  rw [hermitianStructure.inverseDualCompRho_from_doubleRho A commute hθ, hr]

end Wormholes.Bordisms.HermitianStructure
