module

public import Wormholes.BURegularVectors
public import Wormholes.HSProjectorOperations

/-!
# Cylinders compressed to the image of a projection

Apply the outgoing projection and use the dagger for the incoming
projection. On Hilbert–Schmidt morphisms this gives the compression
of the corresponding bounded morphisms. The projections need not
be Hilbert–Schmidt.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (cylinders : bordisms.CylinderSemigroup) {A B : ProjectorImage bordisms partitionFunction traceFolds}

/-- Compression on the two open ends of the overlap. -/
def compressKet (A B : ProjectorImage bordisms partitionFunction traceFolds)
    (k : bordisms.HSHom partitionFunction A.obj B.obj) :
    bordisms.HSHom partitionFunction A.obj B.obj :=
  B.projector A.obj (bordisms.dagger partitionFunction (A.projector B.obj (bordisms.dagger partitionFunction k)))

theorem compressKet_apply (k : bordisms.HSHom partitionFunction A.obj B.obj) {V : Obj}
    (x : bordisms.HSHom partitionFunction V A.obj) :
    compose partitionFunction traceFolds V A.obj B.obj (compressKet A B k) x =
      B.projector V (compose partitionFunction traceFolds V A.obj B.obj k (A.projector V x)) := by
  have h := multiplier_balance partitionFunction traceFolds A.isProjector.mem (bordisms.dagger
    partitionFunction k) x
  change compose partitionFunction traceFolds V A.obj B.obj (bordisms.dagger partitionFunction
    (bordisms.dagger partitionFunction k)) ((A.projector V).adjoint x) =
    _ at h
  rw [bordisms.dagger_invol, A.isProjector.self] at h
  rw [compressKet, ← multiplier_compose partitionFunction traceFolds B.isProjector.mem, h]

theorem compressKet_regular (k : bordisms.HSHom partitionFunction A.obj B.obj) :
    regularL partitionFunction traceFolds (compressKet A B k) =
      (imageι partitionFunction traceFolds A ≫ regularArrow partitionFunction traceFolds k ≫
        imageπ partitionFunction traceFolds B).val := by
  funext V
  exact ContinuousLinearMap.ext fun x => compressKet_apply k x

/-- Compress the cylinder ket at both boundaries. -/
def cylinderKet (A : ProjectorImage bordisms partitionFunction traceFolds) (s : ℝ) :
    bordisms.HSHom partitionFunction A.obj A.obj :=
  compressKet A A (bordisms.ket partitionFunction (cylinders.cyl A.obj s))

/-- The operator cut down by the same inclusion and retraction. -/
def cylinderEnd (A : ProjectorImage bordisms partitionFunction traceFolds) (s : ℝ) : A ⟶ A :=
  imageι partitionFunction traceFolds A ≫ regularArrow partitionFunction traceFolds (bordisms.ket
    partitionFunction (cylinders.cyl A.obj s)) ≫ imageπ partitionFunction traceFolds A

theorem cylinderKet_regular (A : ProjectorImage bordisms partitionFunction traceFolds) (s : ℝ) :
    regularL partitionFunction traceFolds (cylinderKet cylinders A s) = (cylinderEnd cylinders A s).val :=
  compressKet_regular (A := A) (B := A) _

theorem cylinderKet_identity (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) (V : Obj) (s : ℝ) :
    cylinderKet cylinders (identityProjector partitionFunction traceFolds V) s = bordisms.ket partitionFunction
      (cylinders.cyl V s) :=
  bordisms.dagger_invol partitionFunction _

theorem cylinderEnd_strong (A : ProjectorImage bordisms partitionFunction traceFolds) {V : Obj}
    (x : bordisms.HSHom partitionFunction V A.obj) :
    Tendsto (fun s => (cylinderEnd cylinders A s).val V x) (𝓝[>] 0) (𝓝 (A.projector V x)) := by
  have h := (A.projector V).continuous.continuousAt.tendsto.comp
    (left_cylinder_strong partitionFunction traceFolds cylinders V A.obj (A.projector V x))
  rw [A.isProjector.idem] at h
  exact h

/-- A norm limit of cylinder kets must represent the identity of the image. -/
theorem cylinderKet_limit_regular {k : bordisms.HSHom partitionFunction A.obj A.obj}
    (hk : Tendsto (cylinderKet cylinders A) (𝓝[>] 0) (𝓝 k)) : regularL partitionFunction traceFolds k =
      A.projector := by
  funext V
  apply ContinuousLinearMap.ext
  intro x
  have h := ((compose partitionFunction traceFolds V A.obj A.obj).flip x).continuous.continuousAt.tendsto.comp hk
  refine tendsto_nhds_unique h ((cylinderEnd_strong cylinders A x).congr' ?_)
  exact Eventually.of_forall fun s =>
    congrArg (fun leftFamily : bordisms.LeftFamily partitionFunction A.obj A.obj => leftFamily V x)
      (cylinderKet_regular cylinders A s).symm

theorem cylinderKet_tendsto (a : A.HSProjector) :
    Tendsto (cylinderKet cylinders A) (𝓝[>] 0) (𝓝 a.ket) := by
  have h := cylinderEnd_strong cylinders A a.ket
  rw [a.fix cylinders] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change a.outKet (cylinderEnd cylinders A s) = _
  exact regularL_injective partitionFunction traceFolds cylinders ((a.outKet_regular _).trans
    (cylinderKet_regular cylinders A s).symm)

theorem cylinderKet_limit_iff (A : ProjectorImage bordisms partitionFunction traceFolds)
    (k : bordisms.HSHom partitionFunction A.obj A.obj) :
    Tendsto (cylinderKet cylinders A) (𝓝[>] 0) (𝓝 k) ↔ regularL partitionFunction traceFolds k = A.projector :=
  ⟨cylinderKet_limit_regular cylinders, fun h => cylinderKet_tendsto cylinders ⟨k,h⟩⟩

end Wormholes.TracePairingData.CBU
