module

public import Wormholes.InsertionOperators

/-!
# Frame identities on the linear span of kernel vectors
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams.OrthonormalInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  {K J : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  {ι₀ : Type*} [Fintype ι₀] {A : ι₀ → TensorInsertion symmetricLaws sectors K diagrams} {k : K.HSProjector}
  (h : OrthonormalInsertions A k) (j : J.HSProjector) (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T

attribute [local irreducible] kernelOfHom

include h

/-- Orthogonality of the insertions gives Iₐ† I_b = δₐb 1. -/
theorem take_insertFactor (c d : ι₀) (v : 𝓥 J) :
    (A c).insertionAdjoint k j T ((A d).insertionOp k j T v) = if c = d then v else 0 := by
  have ho : ((A c).insertionAdjoint k j T).comp ((A d).insertionOp k j T) =
      (if c = d then (1 : ℂ) else 0) • (LinearMap.id : 𝓥 J →ₗ[ℂ] 𝓥 J) := by
    apply vec_ext
    intro p
    simp only [LinearMap.comp_apply, TensorInsertion.insertionOp_vec, TensorInsertion.insertionAdjoint_vec,
      LinearMap.smul_apply, LinearMap.id_apply]
    apply state_ext
    intro q
    change diagrams.kernelOfHom cylinders dIntegral T
      (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
        (((A d).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p)) q =
      (if c = d then (1 : ℂ) else 0) * diagrams.kernelOfHom cylinders dIntegral T p q
    calc
      _ = diagrams.kernelOfHom cylinders dIntegral T
          (((A d).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p)
          (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward q) :=
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).symm j
          (symmetricLaws.prodHSProjector k j)).adjoint T _ q
      _ = _ := by
        rw [h.columns T j d c]
        by_cases hc : c = d <;> simp only [hc, eq_comm, ite_true, ite_false, one_mul, zero_mul]
  by_cases hc : c = d <;> simpa [hc] using DFunLike.congr_fun ho v

/-- Completeness of the insertions gives ∑ₐ Iₐ Iₐ† = 1. -/
theorem put_take (v : 𝓥 (symmetricLaws.prod K J)) :
    (∑ c, (A c).insertionOp k j T ((A c).insertionAdjoint k j T v)) = v := by
  have ho : (∑ c, ((A c).insertionOp k j T).comp ((A c).insertionAdjoint k j T)) =
      (LinearMap.id : 𝓥 (symmetricLaws.prod K J) →ₗ[ℂ] 𝓥 (symmetricLaws.prod K J)) := by
    apply vec_ext
    intro p
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorInsertion.insertionAdjoint_vec,
      TensorInsertion.insertionOp_vec, LinearMap.id_apply]
    apply state_ext
    intro q
    simp only [Submodule.coe_sum, Finset.sum_apply, vec_apply, TensorInsertion.insertFactor]
    simp_rw [AdjointPair.adjoint]
    exact h.rows T j p q
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
    DFunLike.congr_fun ho v

end Wormholes.TracePairingData.MorphismDiagrams.OrthonormalInsertions
