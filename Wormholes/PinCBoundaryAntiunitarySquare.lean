module

public import Wormholes.PinCCollarBoundaryRho
public import Wormholes.SpatialAntiunitarySquare

/-!
# The square of 𝒯̂ for disjoint unions of Pinᶜ collars

The hypotheses concern gluing of bordisms and the identities used
in reconstruction. The choices of ρ and the twist θ on the spatial
manifolds, and the identification of the double dual with the original
object, are already specified by the construction.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

open TracePairingData TracePairingData.CBU Wormholes.Spatial
open Boundary (empty ComponentwiseIso)
open Boundary.HermitianData (Compatible hermitianStructure)

universe w c z h y n

variable {d : Axis L}

variable {Closed : Type c} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {bordisms : Bordisms.{c,_,z} Closed (Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))}
    {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {J : Bordisms.Conjugation cylinders}
  {he : bordisms.empty = empty (CollarWithReflections.{r,l,u,v,m,j,a} V b d)} {hs : bordisms.disj = Boundary.sum}
  {post : ∀ {X Y Z}, ComponentwiseIso Y Z → bordisms.Hom X Y → bordisms.Hom X Z}
  {δ : ∀ A, ComponentwiseIso A (bordisms.bar (bordisms.bar A))}
  (T : (boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d).PartialDuality he hs post δ ht J)
  (e : bordisms.bar = (Boundary.map (bar d)).obj)
  (E : ((boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d).ops he hs post δ ht J).BoundaryGeometry.{h})
  (g : Compatible T e E) (A : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d))

local notation "boundaryOps" => Boundary.HermitianData.ops (boundaryData d) he hs post δ ht J
local notation "hermitianOnBoundaries" => hermitianStructure T e E g

theorem 𝒯SquareIso_eq_id :
    (hermitianOnBoundaries).𝒯SquareIso A ((boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d).bar_sq_at e A) = (boundaryOps).ident A :=
  Boundary.HermitianData.𝒯SquareIso_eq_id T e E g A

variable (Y : Bordisms.Diagrams E)

include T g Y

theorem post_eq {D : Boundary.{w} (CollarWithReflections.{r,l,u,v,m,j,a} V b d)} (p : bordisms.Hom D A) :
    (boundaryOps).post ((boundaryOps).double A) p =
      (boundaryOps).post (identityAlong (boundaryOps) ((boundaryData.{r,l,u,v,m,j,a} (V := V) (b := b) d).bar_sq_at e A)) p :=
  Boundary.HermitianData.post_eq T e E g A Y p

variable {partitionFunction : PartitionFunction bordisms.reflection} {traceFolds :
  bordisms.tracePairingData.TraceFolds}

theorem 𝒯_square_eq_id (𝒵 : FunctorialQFT.{y} (boundaryOps) partitionFunction) (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A x)) x :=
  Boundary.HermitianData.𝒯_square_eq_id T e E g A Y 𝒵 x

variable (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (U : Y.laws.TensoratorMatrices sectors) (hU : U ∈ Y.laws.coherentTensorators sectors E.unitorLaws E.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws E sectors U hU

theorem extended𝒯_square_eq_id :
    ∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{n}.obj
      (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (bordisms.bar A)
        (𝒯̂ A x)) x :=
  Boundary.HermitianData.extended𝒯_square_eq_id T e E g A Y sectors U hU

end Wormholes.PinPlus.PinC.CollarWithReflections
