module

public import Wormholes.BUOverlapConjugation
public import Wormholes.VonNeumannNorm

/-!
# Transport of the simultaneous collar limit

The regular operators of a single family of completed arrows converge
strongly at every auxiliary boundary. After conjugation the same family
of conjugated arrows suffices, even at a boundary which is only isomorphic
to a conjugate. A bounded limit commutes with the entire right commutant.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B C : Obj}

/-- Conjugate the approximating state at each positive cylinder parameter. -/
def conjugateApproximant (T : vNHom partitionFunction traceFolds A B) (t : ℝ) :
    bordisms.HSHom partitionFunction (kets.bar A) (kets.bar B) :=
  hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B (T.val A (bordisms.ket
    partitionFunction (cylinders.cyl A t)))

/-- Convergence after any pair of antiunitaries intertwining regular
multiplication on the indicated auxiliary boundaries. -/
theorem conjugateApproximant_tendsto (T : vNHom partitionFunction traceFolds A B) {X Y : Obj}
    (e : bordisms.HSHom partitionFunction X A ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction Y (kets.bar A))
    (d : bordisms.HSHom partitionFunction X B ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction Y (kets.bar B))
    (h : ∀ a x, d (compose partitionFunction traceFolds X A B a x) =
      compose partitionFunction traceFolds _ _ _ (hsConjugation symmetricLaws unitorLaws partitionFunction
        traceFolds A B a) (e x))
    (x : bordisms.HSHom partitionFunction X A) :
    Tendsto (fun t => regularL partitionFunction traceFolds (conjugateApproximant symmetricLaws unitorLaws
      partitionFunction traceFolds T t) Y (e x))
      (𝓝[>] 0) (𝓝 (d (T.val X x))) := by
  apply ((d.continuous.tendsto _).comp
    (regularL_approx partitionFunction traceFolds cylinders (rightLinear_of_inBicommutant partitionFunction
      traceFolds T.property) X x)).congr'
  exact Eventually.of_forall fun t => h _ x

/-- A bounded family in the simultaneous strong closure of regular
multipliers belongs to the double commutant. -/
theorem inBicommutant_of_regular_limit {leftFamily : bordisms.LeftFamily partitionFunction A B}
    {ι : Type*} {l : Filter ι} [l.NeBot] (a : ι → bordisms.HSHom partitionFunction A B)
    (hb : ∃ M : ℝ, ∀ X, ‖leftFamily X‖ ≤ M)
    (h : ∀ X x, Tendsto (fun i => regularL partitionFunction traceFolds (a i) X x) l (𝓝 (leftFamily X x))) :
    InBicommutant partitionFunction traceFolds leftFamily := by
  refine ⟨hb, ?_⟩
  intro X Y intertwiner hU x
  apply tendsto_nhds_unique (h X (intertwiner A x))
  apply (((intertwiner B).continuous.tendsto _).comp (h Y x)).congr'
  exact Eventually.of_forall fun i => ((regularL_inBicommutant partitionFunction traceFolds
    (a i)).2 intertwiner hU x).symm

include cylinders in
/-- The single component based at the source already determines the
whole double-commutant arrow. -/
theorem double_source_ext {T V : vNHom partitionFunction traceFolds A B}
    (h : T.val A = V.val A) : T = V := by
  apply Subtype.ext
  funext X
  apply ContinuousLinearMap.ext
  intro x
  have ht := regularL_approx partitionFunction traceFolds cylinders (rightLinear_of_inBicommutant
    partitionFunction traceFolds T.property) X x
  rw [h] at ht
  exact tendsto_nhds_unique ht
    (regularL_approx partitionFunction traceFolds cylinders (rightLinear_of_inBicommutant partitionFunction
      traceFolds V.property) X x)

end Wormholes.TracePairingData.CBU
