module

public import Wormholes.BUOverlapTranspose

/-!
# Transposition and precomposition in 𝒞_BU^HS

Under transposition, precomposition by a bordism f corresponds to
postcomposition by (f̄)†. The identity for arbitrary Hilbert–Schmidt
morphisms follows by letting the cylinder parameter tend to zero.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B C V : Obj}

/-- The geometric leg can change its boundary while the other two
arrows range over the completed spaces. -/
theorem ketHom_partial_comp_pre (f : bordisms.Hom C A) (g : bordisms.HSHom partitionFunction B V)
    (b : bordisms.HSHom partitionFunction A B) :
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ g
      (bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f))))
        (kets.ketHomUnitary partitionFunction _ _ b) =
      kets.ketHomUnitary partitionFunction _ _ (compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ g b) (bordisms.ket partitionFunction f)) := by
  induction g using (bordisms.homKernel partitionFunction B V).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, smul_apply, hx]
  | hket g =>
    induction b using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul r x hx => simp only [map_smul, smul_apply, hx]
    | hket b =>
      rw [disjointUnion.tensor_ket, kets.ketHomUnitary_ket, compose_ket, compose_ket, compose_ket,
        kets.ketHomUnitary_ket, symmetricLaws.glue.slide]

include unitorLaws

theorem transposeOverlap_pre_comp (f : bordisms.Hom C A) (g : bordisms.HSHom partitionFunction B B)
    (b : bordisms.HSHom partitionFunction A B) :
    transposeOverlap symmetricLaws partitionFunction C B (compose partitionFunction traceFolds _ _ _
      (compose partitionFunction traceFolds _ _ _ g b) (bordisms.ket partitionFunction f)) =
      compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (bordisms.dag
          (symmetricLaws.glue.conj f))) (transposeOverlap symmetricLaws partitionFunction A B b))
        (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B g) := by
  simp only [transposeOverlap, dualizeKetOutput, LinearIsometryEquiv.trans_apply]
  rw [← ketHom_partial_comp_pre symmetricLaws partitionFunction traceFolds, KetBoundaryIsos.swap_compose
    partitionFunction traceFolds symmetricLaws.coherent,
    ← removeUnitSource_comp symmetricLaws.ketBoundaryIsos symmetricLaws.glue
      unitorLaws, ← symmetricLaws.dualizeRightOutput_comp traceFolds]
  unfold SpatialData.emptyKet
  rw [spatial.unit_right]

/-- The transpose of b ∘ f is (f̄)† composed with the transpose of b. -/
theorem transposeOverlap_pre (f : bordisms.Hom C A) (b : bordisms.HSHom partitionFunction A B) :
    transposeOverlap symmetricLaws partitionFunction C B (compose partitionFunction traceFolds _ _ _ b
      (bordisms.ket partitionFunction f)) =
      compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (bordisms.dag
        (symmetricLaws.glue.conj f))) (transposeOverlap symmetricLaws partitionFunction A B b) := by
  apply tendsto_nhds_unique (((transposeOverlap symmetricLaws partitionFunction C B).continuous.tendsto _).comp
    (left_cylinder_strong partitionFunction traceFolds cylinders C B (compose partitionFunction traceFolds
      _ _ _ b (bordisms.ket partitionFunction f))))
  apply (right_cylinder_strong partitionFunction traceFolds cylinders (kets.bar B) (kets.bar C)
    (compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (bordisms.dag
      (symmetricLaws.glue.conj f))) (transposeOverlap symmetricLaws partitionFunction A B b))).congr'
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp] with t ht
  change compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _
    (bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f)))
    (transposeOverlap symmetricLaws partitionFunction A B b)) (bordisms.ket partitionFunction (cylinders.cyl
      (kets.bar B) t)) =
    transposeOverlap symmetricLaws partitionFunction C B (compose partitionFunction traceFolds _ _ _
      (bordisms.ket partitionFunction (cylinders.cyl B t))
      (compose partitionFunction traceFolds _ _ _ b (bordisms.ket partitionFunction f)))
  rw [← compose_assoc partitionFunction traceFolds (bordisms.ket partitionFunction (cylinders.cyl B t)),
    transposeOverlap_pre_comp symmetricLaws unitorLaws,
    transposeEnd_cylinder symmetricLaws partitionFunction B ht]

end Wormholes.TracePairingData.CBU
