module

public import Wormholes.BUOverlapPartialDuality
public import Wormholes.BUUnitorSource

/-!
# Transposition and composition of Hilbert–Schmidt morphisms

After partial duality, use ∅ ⊔ B̄ ≅ B̄. The resulting unitary
𝒞_BU^HS(A → B) ≃ 𝒞_BU^HS(B̄ → Ā) interchanges postcomposition
and precomposition by the transpose. The proof takes the strong
limits of the cylinder operators one at a time.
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
  {A B : Obj}

/-- Transposition from partial duality and the left unitor. -/
def transposeOverlap (A B : Obj) : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction
    (kets.bar B) (kets.bar A) :=
  (dualizeKetOutput symmetricLaws partitionFunction A B).trans (removeUnitSource symmetricLaws.ketBoundaryIsos
    partitionFunction (kets.bar B) (kets.bar A))

theorem transposeOverlap_ket (b : bordisms.Hom A B) :
    transposeOverlap symmetricLaws partitionFunction A B (bordisms.ket partitionFunction b) =
      bordisms.ket partitionFunction (bordisms.dag ((symmetricLaws.ketBoundaryIsos.postEquiv (boundaryOps.unitL
        (kets.bar B))).symm
        (bordisms.dag (symmetricLaws.ketBoundaryIsos.dualizeRightOutput spatial.empty (kets.bar A) B
          (boundaryOps.post (boundaryOps.swap B (kets.bar A)) (kets.ketBordism A B b)))))) := by
  rw [transposeOverlap, LinearIsometryEquiv.trans_apply, dualizeKetOutput_ket, removeUnitSource_ket]

include unitorLaws

theorem transposeOverlap_comp (f : bordisms.HSHom partitionFunction A A)
    (g : bordisms.HSHom partitionFunction B B) (b : bordisms.HSHom partitionFunction A B) :
    transposeOverlap symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _
      (compose partitionFunction traceFolds _ _ _ g b) f) =
      compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ (symmetricLaws.ketBoundaryIsos.transposeEnd
          partitionFunction A f) (transposeOverlap symmetricLaws partitionFunction A B b))
        (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B g) := by
  simp only [transposeOverlap, LinearIsometryEquiv.trans_apply]
  rw [dualizeKetOutput_comp, removeUnitSource_comp symmetricLaws.ketBoundaryIsos symmetricLaws.glue unitorLaws]

theorem transposeOverlap_left (g : bordisms.HSHom partitionFunction B B)
    (b : bordisms.HSHom partitionFunction A B) :
    transposeOverlap symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _ g b) =
      compose partitionFunction traceFolds _ _ _ (transposeOverlap symmetricLaws partitionFunction A B b)
        (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B g) := by
  apply tendsto_nhds_unique (((transposeOverlap symmetricLaws partitionFunction A B).continuous.tendsto _).comp
    (right_cylinder_strong partitionFunction traceFolds cylinders A B (compose partitionFunction traceFolds
      _ _ _ g b)))
  apply (left_cylinder_strong partitionFunction traceFolds cylinders (kets.bar B) (kets.bar A)
    (compose partitionFunction traceFolds _ _ _ (transposeOverlap symmetricLaws partitionFunction A B b)
      (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B g))).congr'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  change compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (cylinders.cyl
    (kets.bar A) t))
    (compose partitionFunction traceFolds _ _ _ (transposeOverlap symmetricLaws partitionFunction A B b)
      (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B g)) =
    transposeOverlap symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _
      (compose partitionFunction traceFolds _ _ _ g b) (bordisms.ket partitionFunction (cylinders.cyl A t)))
  rw [transposeOverlap_comp symmetricLaws unitorLaws, transposeEnd_cylinder symmetricLaws partitionFunction
    A ht, compose_assoc]

theorem transposeOverlap_right (f : bordisms.HSHom partitionFunction A A)
    (b : bordisms.HSHom partitionFunction A B) :
    transposeOverlap symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _ b f) =
      compose partitionFunction traceFolds _ _ _ (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction
        A f) (transposeOverlap symmetricLaws partitionFunction A B b) := by
  apply tendsto_nhds_unique (((transposeOverlap symmetricLaws partitionFunction A B).continuous.tendsto _).comp
    (left_cylinder_strong partitionFunction traceFolds cylinders A B (compose partitionFunction traceFolds
      _ _ _ b f)))
  apply (right_cylinder_strong partitionFunction traceFolds cylinders (kets.bar B) (kets.bar A)
    (compose partitionFunction traceFolds _ _ _ (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction
      A f) (transposeOverlap symmetricLaws partitionFunction A B b))).congr'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  change compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _
    (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction A f)
    (transposeOverlap symmetricLaws partitionFunction A B b)) (bordisms.ket partitionFunction (cylinders.cyl
      (kets.bar B) t)) =
    transposeOverlap symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _
      (bordisms.ket partitionFunction (cylinders.cyl B t)) (compose partitionFunction traceFolds _ _ _ b f))
  rw [← compose_assoc partitionFunction traceFolds (bordisms.ket partitionFunction (cylinders.cyl B t)),
    transposeOverlap_comp symmetricLaws unitorLaws,
    transposeEnd_cylinder symmetricLaws partitionFunction B ht]

end Wormholes.TracePairingData.CBU
