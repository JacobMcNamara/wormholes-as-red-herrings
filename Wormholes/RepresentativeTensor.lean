module

public import Wormholes.RecoverSectorUnitaries

/-!
# Testing tensor compatibility on representative sectors

Transporting representative-sector vectors along regular multiplier arrows
gives a dense spanning family in every state space. Tensor naturality and
comparison naturality propagate tensor compatibility to these transported
vectors. Continuity and bilinearity then extend it to all pairs of states.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

open EuclideanEvolution

/-- Tensor compatibility on every pair of representative sectors implies
tensor compatibility on the entire state spaces of the two realizations. -/
theorem tensor_of_representatives (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (h : ∀ (i j : sectors.Index) (x : 𝒵₁.sectorFiber sectors i) (y : 𝒵₁.sectorFiber sectors j),
      u.app (disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj)
        (𝒵₁.gradedTensor.pure _ _ x.val y.val) =
      𝒵₂.gradedTensor.pure _ _ (u.app _ x.val) (u.app _ y.val)) :
    ∀ A B (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B),
      u.app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
        𝒵₂.gradedTensor.pure A B (u.app A x) (u.app B y) := by
  have hminimal : ∀ A B (v : ImageVectorData 𝒵₁.presentation sectors.rep A)
      (w : ImageVectorData 𝒵₁.presentation sectors.rep B),
      u.app (disjointUnion.obj A B)
        (𝒵₁.gradedTensor.pure A B (imageVector 𝒵₁.presentation sectors.rep A v)
          (imageVector 𝒵₁.presentation sectors.rep B w)) =
        𝒵₂.gradedTensor.pure A B (u.app A (imageVector 𝒵₁.presentation sectors.rep A v))
          (u.app B (imageVector 𝒵₁.presentation sectors.rep B w)) := by
    rintro A B ⟨i, f, x⟩ ⟨j, g, y⟩
    let leftFamily₁ : bordisms.LeftFamily partitionFunction (sectors.rep i).obj A := f.val
    let leftFamily₂ : bordisms.LeftFamily partitionFunction (sectors.rep j).obj B := g.val
    let hf : InBicommutant partitionFunction identities.traceFolds leftFamily₁ := f.property.1
    let hg : InBicommutant partitionFunction identities.traceFolds leftFamily₂ := g.property.1
    let hp := identities.partialComposition.product_inBicommutant partitionFunction identities.traceFolds
      cylinders identities.gluing hf hg
    simp only [imageVector, imageOfIdentityUnitary_apply, imageAction_apply]
    change u.app (disjointUnion.obj A B)
      (𝒵₁.gradedTensor.pure A B (𝒵₁.extended hf x.val) (𝒵₁.extended hg y.val)) =
      𝒵₂.gradedTensor.pure A B (u.app A (𝒵₁.extended hf x.val)) (u.app B (𝒵₁.extended hg y.val))
    rw [← 𝒵₁.tensor hf hg]
    change u.app (disjointUnion.obj A B)
      (lift 𝒵₁.presentation hp (𝒵₁.gradedTensor.pure (sectors.rep i).obj (sectors.rep j).obj x.val y.val)) = _
    rw [u.lift_natural 𝒵₁.presentation 𝒵₂.presentation hp, h i j x y]
    change 𝒵₂.extended hp (𝒵₂.gradedTensor.pure (sectors.rep i).obj (sectors.rep j).obj
      (u.app (sectors.rep i).obj x.val) (u.app (sectors.rep j).obj y.val)) = _
    rw [𝒵₂.tensor hf hg]
    change 𝒵₂.gradedTensor.pure A B
      (lift 𝒵₂.presentation hf (u.app (sectors.rep i).obj x.val))
      (lift 𝒵₂.presentation hg (u.app (sectors.rep j).obj y.val)) =
      𝒵₂.gradedTensor.pure A B (u.app A (lift 𝒵₁.presentation hf x.val))
        (u.app B (lift 𝒵₁.presentation hg y.val))
    rw [u.lift_natural 𝒵₁.presentation 𝒵₂.presentation hf,
      u.lift_natural 𝒵₁.presentation 𝒵₂.presentation hg]
  let c := fun A => (u.app A).toContinuousLinearEquiv.toContinuousLinearMap
  intro A B x y
  have hdA := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (imageVector_dense 𝒵₁.presentation sectors A)
  have hdB := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (imageVector_dense 𝒵₁.presentation sectors B)
  have he : (c (disjointUnion.obj A B)).comp ((𝒵₁.gradedTensor.pure A B).flip y) =
      ((𝒵₂.gradedTensor.pure A B).flip (c B y)).comp (c A) := by
    apply ContinuousLinearMap.ext_on hdA
    rintro _ ⟨v, rfl⟩
    have he' : (c (disjointUnion.obj A B)).comp (𝒵₁.gradedTensor.pure A B (imageVector 𝒵₁.presentation
      sectors.rep A v)) =
        (𝒵₂.gradedTensor.pure A B (c A (imageVector 𝒵₁.presentation sectors.rep A v))).comp (c B) := by
      apply ContinuousLinearMap.ext_on hdB
      rintro _ ⟨w, rfl⟩
      exact hminimal A B v w
    exact DFunLike.congr_fun he' y
  exact DFunLike.congr_fun he x

end Realization
end Wormholes.TracePairingData
