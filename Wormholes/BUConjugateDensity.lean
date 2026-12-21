module

public import Wormholes.BUConjugateSewing

/-!
# Density of the kets of (N̄)†

As N ranges over bordisms A ⟶ B the kets of (N̄)† span a dense
subspace of the Hilbert space of morphisms B̄ ⟶ Ā. Cut off a
positive cylinder at B. Surjectivity of the transpose on
endomorphisms and density of the original kets give the result.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

include unitorLaws traceFolds

/-- The reflected conjugate is contravariant on completed kets. -/
theorem daggerConjugate_comp_ket {A B C : Obj} (f : bordisms.Hom B C) (g : bordisms.Hom A B) :
    bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj (bordisms.comp f g))) =
      compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (bordisms.dag
        (symmetricLaws.glue.conj g)))
        (bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f))) := by
  have h := congrArg (bordisms.dagger partitionFunction) (conjugate_comp_ket symmetricLaws unitorLaws
    partitionFunction traceFolds f g)
  rw [dagger_compose, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.dagger_ket] at h
  exact h

/-- The linear span of |(N̄)†⟩, for N : A ⟶ B, is dense. -/
theorem daggerConjugate_dense (A B : Obj) :
    (Submodule.span ℂ (Set.range (fun f : bordisms.Hom A B =>
      bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f))))).topologicalClosure = ⊤ := by
  let V := Submodule.span ℂ (Set.range (fun f : bordisms.Hom A B => bordisms.ket partitionFunction
    (bordisms.dag (symmetricLaws.glue.conj f))))
  let M := V.topologicalClosure
  have hc : IsClosed (M : Set (bordisms.HSHom partitionFunction (kets.bar B) (kets.bar A))) :=
    V.isClosed_topologicalClosure
  have hm (g : bordisms.Hom A B) (z : bordisms.HSHom partitionFunction (kets.bar B) (kets.bar B)) :
      compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (bordisms.dag
        (symmetricLaws.glue.conj g))) z ∈ M := by
    obtain ⟨x, rfl⟩ := (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B).surjective z
    induction x using (bordisms.homKernel partitionFunction B B).induction_ket with
    | hclosed =>
      exact hc.preimage ((compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction
        (bordisms.dag (symmetricLaws.glue.conj g)))).continuous.comp
        (symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction B).continuous)
    | hzero => rw [map_zero, map_zero]; exact M.zero_mem
    | hadd x y hx hy => rw [map_add, map_add]; exact M.add_mem hx hy
    | hsmul c x hx => rw [map_smul, map_smul]; exact M.smul_mem c hx
    | hket f =>
      rw [symmetricLaws.ketBoundaryIsos.transposeEnd_ket partitionFunction symmetricLaws.glue,
        conjugate_dagger_ket symmetricLaws unitorLaws partitionFunction traceFolds, bordisms.dagger_ket,
        ← daggerConjugate_comp_ket symmetricLaws unitorLaws partitionFunction traceFolds]
      exact V.le_topologicalClosure (Submodule.subset_span ⟨bordisms.comp f g, rfl⟩)
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨x, rfl⟩ := (transposeOverlap symmetricLaws partitionFunction A B).surjective z
  change transposeOverlap symmetricLaws partitionFunction A B x ∈ M
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact hc.preimage (transposeOverlap symmetricLaws partitionFunction A B).continuous
  | hzero => rw [map_zero]; exact M.zero_mem
  | hadd x y hx hy => rw [map_add]; exact M.add_mem hx hy
  | hsmul c x hx => rw [map_smul]; exact M.smul_mem c hx
  | hket f =>
    change transposeOverlap symmetricLaws partitionFunction A B (bordisms.ket partitionFunction f) ∈ M
    obtain ⟨t, _, g, rfl⟩ := cylinders.cut f
    rw [← compose_ket partitionFunction traceFolds, transposeOverlap_pre symmetricLaws unitorLaws
      partitionFunction traceFolds]
    exact hm g _

end Wormholes.TracePairingData.CBU
