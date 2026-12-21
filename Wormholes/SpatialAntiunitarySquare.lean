module

public import Wormholes.SpatialBordismHermitianStructure
public import Wormholes.BUAntiunitarySquareTest

/-!
# The square of 𝒯̂ on a finite disjoint union

In the Pin⁺ convention (ρ_{B̄}^∨)⁻¹ ∘ ρ_B is the twist θ_B.
Composing with the twist in the ket formula gives θ_B² = id_B.
This proves that 𝒯̂ squares to the identity both for a given QFT
and for the QFT constructed from the baby universe category.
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
  {δ : ∀ A, ComponentwiseIso A (bordisms.bar (bordisms.bar A))}
  (partialDuality : hermitianData.PartialDuality he hs post δ ht J)
  (e : bordisms.bar = (map hermitianData.bar).obj)
  (E : (hermitianData.ops he hs post δ ht J).BoundaryGeometry.{a}) (g : Compatible partialDuality e E)
  (A : Boundary.{w} Component)

open TracePairingData.CBU
local notation "boundaryOps" => hermitianData.ops he hs post δ ht J
local notation "hermitianOnBoundaries" => hermitianStructure partialDuality e E g


theorem identityAlong_eq (hermitianData : HermitianData Component) (he : bordisms.empty = empty Component)
    (hs : bordisms.disj = sum)
    (post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z)
    (δ : ∀ A, ComponentwiseIso A (bordisms.bar (bordisms.bar A))) (ht : cylinders.Thermal)
      (J : Bordisms.Conjugation cylinders)
    {X Y : Boundary.{w} Component} (h : X = Y) :
    identityAlong (hermitianData.ops he hs post δ ht J) h = eqToHom h := by
  cases h
  rfl

theorem 𝒯SquareIso_eq_id :
    (hermitianOnBoundaries).𝒯SquareIso A (hermitianData.bar_sq_at e A) = (boundaryOps).ident A := by
  apply ((hermitianOnBoundaries).𝒯SquareIso_eq_ident_iff A (hermitianData.bar_sq_at e A)).mpr
  rw [identityAlong_eq]
  exact hermitianData.twistAt_eq e A

variable (Y : Bordisms.Diagrams E)

include Y partialDuality g

theorem post_eq {U : Boundary.{w} Component} (p : bordisms.Hom U A) :
    (boundaryOps).post ((boundaryOps).double A) p = (boundaryOps).post (identityAlong (boundaryOps) (hermitianData.bar_sq_at e A)) p := by
  erw [(hermitianOnBoundaries).post_𝒯SquareIso A (hermitianData.bar_sq_at e A) Y, 𝒯SquareIso_eq_id partialDuality e E g A,
    E.action.ident]

universe y n
variable {partitionFunction : PartitionFunction bordisms.reflection} {traceFolds :
  bordisms.tracePairingData.TraceFolds}

theorem 𝒯_square_eq_id (𝒵 : FunctorialQFT.{y} (boundaryOps) partitionFunction) (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) x := by
  rw [(hermitianOnBoundaries).𝒯_square_eq_id_iff_𝒯SquareIso A (hermitianData.bar_sq_at e A) Y 𝒵 x,
    𝒯SquareIso_eq_id partialDuality e E g A, 𝒵.ident]

variable (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (U : Y.laws.TensoratorMatrices sectors) (hU : U ∈ Y.laws.coherentTensorators sectors E.unitorLaws E.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws E sectors U hU

theorem extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{n}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x := by
  refine ((hermitianOnBoundaries).extended𝒯_square_eq_id_iff_𝒯SquareIso A (hermitianData.bar_sq_at e A) Y sectors U hU).mpr ?_
  intro s _
  erw [𝒯SquareIso_eq_id partialDuality e E g A, E.action.ident]

end Wormholes.Spatial.Boundary.HermitianData
