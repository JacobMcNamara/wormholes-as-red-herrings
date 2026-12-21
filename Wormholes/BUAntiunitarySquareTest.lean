module

public import Wormholes.GeometricAntiunitaryTest

/-!
# Testing the remaining boundary automorphism on states and cylinder kets

Equality in the reconstructed space is tested after taking the
reflection-positive quotient. No faithfulness of a given theory on
boundary isomorphisms is required.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open TracePairingData TracePairingData.CBU

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "conjugateBoundary" => bordisms.bar

variable (h : A = bordisms.bar (bordisms.bar A))

universe w j
variable (Y : Diagrams boundaryGeometry)
  {partitionFunction : PartitionFunction bordisms.reflection}
    (𝒵 : FunctorialQFT.{j} boundaryOps partitionFunction)

theorem ket_identityAlong_iff (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) {X R S : Obj}
    (e : R = S) (u v : bordisms.Hom X R) :
    bordisms.tracePairingData.ket partitionFunction (boundaryOps.post (identityAlong boundaryOps e) u) =
      bordisms.tracePairingData.ket partitionFunction (boundaryOps.post (identityAlong boundaryOps e) v) ↔
        bordisms.tracePairingData.ket partitionFunction u = bordisms.tracePairingData.ket partitionFunction
        v := by
  subst S
  change bordisms.tracePairingData.ket partitionFunction (boundaryOps.post (boundaryOps.ident R) u) =
    bordisms.tracePairingData.ket partitionFunction (boundaryOps.post (boundaryOps.ident R) v) ↔ _
  erw [boundaryGeometry.action.ident, boundaryGeometry.action.ident]

include Y

theorem 𝒯_square_eq_map_𝒯SquareIso (x : 𝒵.evolution.stateSpace A) :
    Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x) = 𝒵.map (identityAlong boundaryOps h)
      (𝒵.map (hermitianStructure.𝒯SquareIso A h) x) := by
  have hsq : Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x) = 𝒵.map (boundaryOps.double A) x :=
    𝒵.𝒯_square Y.laws.toGluingIdentities boundaryGeometry.twistLaws A x
  erw [hsq, ← 𝒵.comp, hermitianStructure.transport_𝒯SquareIso, 𝒵.comp, ← hermitianStructure.map_double_twist Y,
    ← 𝒵.comp (boundaryOps.twist A) (boundaryOps.twist A), boundaryGeometry.twist_invol, 𝒵.ident]

theorem 𝒯_square_eq_id_iff_𝒯SquareIso (x : 𝒵.evolution.stateSpace A) :
    HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x ↔ 𝒵.map (hermitianStructure.𝒯SquareIso A h) x = x := by
  rw [hermitianStructure.𝒯_square_eq_map_𝒯SquareIso A h Y 𝒵 x]
  have ht := map_identityAlong 𝒵 h (𝒵.map (hermitianStructure.𝒯SquareIso A h) x)
  exact ⟨fun he => eq_of_heq (ht.symm.trans he), fun he => ht.trans (heq_of_eq he)⟩

variable {traceFolds : bordisms.tracePairingData.TraceFolds} (sectors :
  SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem extended𝒯_square_eq_id_iff_𝒯SquareIso :
    (∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
        (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
          (𝒯̂ A x)) x) ↔
      ∀ s, 0 < s → bordisms.tracePairingData.ket partitionFunction (boundaryOps.post
        (hermitianStructure.𝒯SquareIso A h) (cylinders.cyl A s)) =
        bordisms.tracePairingData.ket partitionFunction (cylinders.cyl A s) := by
  refine Iff.trans (extended𝒯_square_eq_id_iff.{w} Y.laws boundaryGeometry sectors T hT A h) ?_
  refine forall_congr' fun s => forall_congr' fun _ => ?_
  erw [hermitianStructure.post_𝒯SquareIso A h Y]
  exact ket_identityAlong_iff boundaryGeometry h _ _

end Wormholes.Bordisms.HermitianStructure
