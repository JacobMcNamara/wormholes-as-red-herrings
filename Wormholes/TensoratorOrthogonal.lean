module

public import Wormholes.TensoratorComponents
public import Wormholes.EntryGram

/-!
# Orthogonality of tensorator entries

Each parameter block is a unitary between finite coordinate spaces.
Its columns and its rows therefore both have identity Gram matrix.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

private theorem unitary_rows {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (V : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) (r s : J) :
    (∑ c : I,
      star (inner ℂ (EuclideanSpace.single r 1) (V (EuclideanSpace.single c 1))) *
        inner ℂ (EuclideanSpace.single s 1) (V (EuclideanSpace.single c 1))) =
      if r = s then (1 : ℂ) else 0 := by
  calc
    _ = ∑ c : I,
        inner ℂ (EuclideanSpace.single s 1) (V (EuclideanSpace.single c 1)) *
          inner ℂ (V (EuclideanSpace.single c 1)) (EuclideanSpace.single r 1) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← inner_conj_symm (V (EuclideanSpace.single c 1)) (EuclideanSpace.single r 1)]
      exact mul_comm _ _
    _ = inner ℂ (EuclideanSpace.single s (1 : ℂ)) (EuclideanSpace.single r 1) := by
      simpa only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun I ℂ).map V).sum_inner_mul_inner
          (EuclideanSpace.single s 1) (EuclideanSpace.single r 1)
    _ = _ := by
      simpa only [eq_comm] using
        (orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℂ)) s r)

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (i j : sectors.Index)

local notation "Out" => sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
  symmetricLaws.coherent.gluing

/-- The tensorator entries have orthonormal columns. -/
theorem entry_gram (a a' : FiberIndex cylinders sectors i) (b b' : FiberIndex cylinders sectors j) :
    (∑ r : Out i j, star ((symmetricLaws.entryIndex sectors i j r.1 r.2 a b).eval tensorators) *
      (symmetricLaws.entryIndex sectors i j r.1 r.2 a' b').eval tensorators) =
      if (a,b) = (a',b') then (1 : ℂ) else 0 :=
  symmetricLaws.gram_eval sectors tensorators (i,j) (a,b) (a',b')

/-- The tensorator entries have orthonormal rows. -/
theorem entry_rows (r s : Out i j) :
    (∑ a : FiberIndex cylinders sectors i, ∑ b : FiberIndex cylinders sectors j,
      star ((symmetricLaws.entryIndex sectors i j r.1 r.2 a b).eval tensorators) *
        (symmetricLaws.entryIndex sectors i j s.1 s.2 a b).eval tensorators) =
      if r = s then (1 : ℂ) else 0 := by
  obtain ⟨V,hV⟩ := (tensorators (i,j)).property
  simp only [entryIndex, SectorRepresentatives.TensoratorEntryIndex.eval, ← hV]
  have hv := unitary_rows V r s
  simp only [Fintype.sum_prod_type] at hv
  convert hv using 1
  rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
