module

public import Wormholes.BUAntiunitarySquareTest
public import Wormholes.BURelabeledCylinderTrace
public import Wormholes.BUOneCylinderQFT

/-!
# Testing 𝒯̂_Ā 𝒯̂_A = 1 using ζ

Choose a single β > 0. Take the ordinary bordism trace (3.28)
of C_A(β), with and without the boundary automorphism inducing
the square of 𝒯̂. Equality of the real parts of ζ on these two
closed 𝓧-manifolds is equivalent to 𝒯̂_Ā 𝒯̂_A = 1 on every vector.
Thus the test gives the same answer for any QFT with partition
function ζ and for the one constructed from the fiber functor.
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
variable (Y : Diagrams boundaryGeometry) {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{j} boundaryOps partitionFunction) (traceFolds : bordisms.tracePairingData.TraceFolds)

include Y traceFolds

theorem 𝒯_square_eq_id_iff_amplitude (s : ℝ) (hs : 0 < s) :
    (∀ x : 𝒵.evolution.stateSpace A, HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x) ↔
      (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (hermitianStructure.𝒯SquareIso A h)
        (cylinders.cyl A s)))).re =
        (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re := by
  refine Iff.trans (forall_congr' (hermitianStructure.𝒯_square_eq_id_iff_𝒯SquareIso A h Y 𝒵)) ?_
  refine (𝒵.map_one_cylinder_iff Y.laws boundaryGeometry traceFolds (hermitianStructure.𝒯SquareIso A h) s
    hs).trans ?_
  exact (post_one_cylinder_iff Y.laws partitionFunction traceFolds (hermitianStructure.𝒯SquareIso A h) s
    hs).trans
    (post_cylinder_iff_amplitude partitionFunction boundaryGeometry.action (hermitianStructure.𝒯SquareIso A
      h) s hs Y.laws traceFolds)

variable (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction traceFolds)
  (T : Y.laws.TensoratorMatrices sectors) (hT : T ∈ Y.laws.coherentTensorators sectors
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws)

attribute [local irreducible] CBU.embedding extended𝒯
local notation "𝒯̂" => extended𝒯 Y.laws boundaryGeometry sectors T hT

theorem extended𝒯_square_eq_id_iff_amplitude (s : ℝ) (hs : 0 < s) :
    (∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
        (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
          (𝒯̂ A x)) x) ↔
      (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (hermitianStructure.𝒯SquareIso A h)
        (cylinders.cyl A s)))).re =
        (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re :=
  (hermitianStructure.extended𝒯_square_eq_id_iff_𝒯SquareIso.{u,v,r,i,a,w} A h Y sectors T hT).trans
    (post_cylinder_iff_amplitude partitionFunction boundaryGeometry.action (hermitianStructure.𝒯SquareIso A
      h) s hs Y.laws traceFolds)

include hermitianStructure h in
theorem 𝒯_square_eq_id_iff_extended𝒯 :
    (∀ x : 𝒵.evolution.stateSpace A, HEq (Y.𝒯 𝒵 (conjugateBoundary A) (Y.𝒯 𝒵 A x)) x) ↔
    (∀ x : extendedSpace sectors (cylinders.collars ht) (CBU.embedding.{w}.obj
        (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction traceFolds)), HEq (𝒯̂ (conjugateBoundary A)
          (𝒯̂ A x)) x) :=
  (hermitianStructure.𝒯_square_eq_id_iff_amplitude A h Y 𝒵 traceFolds 1 one_pos).trans
    (hermitianStructure.extended𝒯_square_eq_id_iff_amplitude.{u,v,r,i,a,w} A h Y traceFolds sectors T hT 1
      one_pos).symm

end Wormholes.Bordisms.HermitianStructure
