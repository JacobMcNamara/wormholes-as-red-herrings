module

public import Wormholes.TensorAmplification
public import Wormholes.InvariantStates
public import Wormholes.ActionFaithful
public import Wormholes.TensorSumInPreparedSubspace

/-!
# The action of an intertwiner on kets

Equation (3.31) gives an embedding of 𝒞_BU^HS(V → A) into ℋ̃_{A ⊔ V̄}.
By Theorem 1.1(c) its image is the G-invariant subspace. Thus for a
G-intertwiner f : ℋ̃_A → ℋ̃_B, f ⊗ 1 takes this image into the corresponding
subspace of ℋ̃_{B ⊔ V̄}.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction) {A B C V : Obj}

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

/-- The isometric embedding induced by N ↦ |N⟩ on B ⊔ Ā. -/
def pairKet (A B : Obj) :
    bordisms.HSHom partitionFunction A B →ₗᵢ[ℂ] 𝒵.evolution.stateSpace (disjointUnion.obj B (kets.bar A)) :=
  (𝒵.presentation A B).ketEmbedding

theorem pairKet_range (A B : Obj) :
    (𝒵.pairKet A B).toLinearMap.range = fixedSubspace (𝒵.action (disjointUnion.obj B (kets.bar A))) := by
  rw [← 𝒵.prepared_eq_fixed]
  ext w
  exact (𝒵.prepared_iff_ket A B w).symm

/-- A bounded linear operator that intertwines the two actions of G. -/
def Equivariant (f : 𝒵.evolution.stateSpace A →L[ℂ] 𝒵.evolution.stateSpace B) : Prop :=
  ∀ (g : 𝒵.Aut) (x : 𝒵.evolution.stateSpace A), f (𝒵.action A g x) = 𝒵.action B g (f x)

variable {𝒵} {f : 𝒵.evolution.stateSpace A →L[ℂ] 𝒵.evolution.stateSpace B}

theorem Equivariant.amplify (hf : 𝒵.Equivariant f) (C : Obj) :
    𝒵.Equivariant (𝒵.gradedTensor.amplify C f) := by
  intro g
  have e : (𝒵.gradedTensor.amplify C f).comp (𝒵.action (disjointUnion.obj A C) g) =
      (𝒵.action (disjointUnion.obj B C) g).comp (𝒵.gradedTensor.amplify C f) := by
    apply 𝒵.gradedTensor.ext_on_pure
    intro x y
    have t (A : Obj) (u : 𝒵.evolution.stateSpace A) (v : 𝒵.evolution.stateSpace C) :
        𝒵.action (disjointUnion.obj A C) g (𝒵.gradedTensor.pure A C u v) =
          𝒵.gradedTensor.pure A C (𝒵.action A g u) (𝒵.action C g v) :=
      𝒵.evolution.symmetry_preserves_tensor 𝒵.gradedTensor.constraints g (A,C) u v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, t,
      𝒵.gradedTensor.amplify_pure, 𝒵.gradedTensor.amplify_pure, t, hf g x]
  exact fun x => DFunLike.congr_fun e x

/-- Acting on the output of a ket gives a ket in the same closed span. -/
theorem Equivariant.pairKet_mem (hf : 𝒵.Equivariant f) (x : bordisms.HSHom partitionFunction V A) :
    𝒵.gradedTensor.amplify (kets.bar V) f (𝒵.pairKet V A x) ∈ (𝒵.pairKet V B).toLinearMap.range := by
  have h : 𝒵.pairKet V A x ∈ (𝒵.pairKet V A).toLinearMap.range := ⟨x,rfl⟩
  rw [𝒵.pairKet_range, mem_fixedSubspace_iff] at h ⊢
  intro g
  rw [← hf.amplify (kets.bar V) g, h]

end Wormholes.TracePairingData.Realization
