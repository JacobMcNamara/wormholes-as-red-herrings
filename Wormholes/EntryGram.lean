module

public import Wormholes.TensoratorEquations

/-!
# Column Gram equations for the tensorator parameters

The fusion dimension formula gives equal numbers of input and output
coordinates in each block. Consequently orthonormal columns are already
a basis. This characterizes the possible entries of all pairwise unitaries
without assuming any further tensor coherence.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

section Coordinates

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem gram_columns (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) (c d : I) :
    (∑ r : J, star (inner ℂ (EuclideanSpace.single r 1) (V (EuclideanSpace.single c 1))) *
      inner ℂ (EuclideanSpace.single r 1) (V (EuclideanSpace.single d 1))) =
        if c = d then 1 else 0 := by
  have he := (V.inner_map_map (EuclideanSpace.single c 1) (EuclideanSpace.single d 1)).trans
    (orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single c d)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  simpa only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply] using he

private theorem unitary_of_gram_columns (hcard : Fintype.card I = Fintype.card J)
    (x : J → I → ℂ)
    (hx : ∀ c d, (∑ r, star (x r c) * x r d) = if c = d then 1 else 0) :
    ∃ V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ J, ∀ r c,
      inner ℂ (EuclideanSpace.single r 1) (V (EuclideanSpace.single c 1)) = x r c := by
  let v : I → EuclideanSpace ℂ J := fun c => WithLp.toLp 2 (fun r => x r c)
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro c d
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply', starRingEnd_apply]
    exact hx c d
  have hdim : Fintype.card I = Module.finrank ℂ (EuclideanSpace ℂ J) :=
    hcard.trans finrank_euclideanSpace.symm
  have hspan := hv.linearIndependent.span_eq_top_of_card_eq_finrank' hdim
  let b := OrthonormalBasis.mk hv hspan.ge
  refine ⟨b.repr.symm, fun r c => ?_⟩
  rw [b.repr_symm_single, EuclideanSpace.inner_single_left, map_one, one_mul]
  have hb : b c = v c := congrFun (OrthonormalBasis.coe_mk hv hspan.ge) c
  rw [hb]

end Coordinates

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- The columns of each block have identity Gram matrix. -/
def Gram (x : sectors.TensoratorEntryIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing → ℂ) : Prop :=
  ∀ (b : sectors.Index × sectors.Index) (c d : sectors.InputIndex cylinders b.1 b.2),
    (∑ r : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing b.1 b.2,
      star (x ⟨b, r, c⟩) * x ⟨b, r, d⟩) = if c = d then 1 else 0

theorem gram_eval (tensorators : symmetricLaws.TensoratorMatrices sectors) : symmetricLaws.Gram sectors
    (fun e => e.eval tensorators) := by
  intro b c d
  obtain ⟨V, hV⟩ := (tensorators b).property
  simp only [SectorRepresentatives.TensoratorEntryIndex.eval, ← hV]
  exact gram_columns V c d

/-- Every assignment satisfying the Gram equations gives a simultaneous
family of unitary tensorator parameters with exactly those entries. -/
theorem exists_parameters_of_gram (x : sectors.TensoratorEntryIndex cylinders
    symmetricLaws.ketBoundaryIsos.partialComposition symmetricLaws.coherent.gluing → ℂ)
    (hx : symmetricLaws.Gram sectors x) : ∃ tensorators : symmetricLaws.TensoratorMatrices sectors, ∀ e,
      e.eval tensorators = x e := by
  have hpair (b : sectors.Index × sectors.Index) :=
    unitary_of_gram_columns
      (sectors.fusion_card cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing (symmetricLaws.integralSectorDimensions sectors) b.1 b.2)
      (fun r c => x ⟨b, r, c⟩) (hx b)
  choose V hV using hpair
  exact ⟨fun b => ⟨_, V b, rfl⟩, fun e => hV e.sectorPair e.row e.col⟩

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
