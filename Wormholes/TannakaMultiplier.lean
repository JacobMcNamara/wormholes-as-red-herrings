module

public import Wormholes.TannakaKet
public import Wormholes.LiftFaithful
public import Wormholes.VonNeumannCategory

/-!
# Recovering every symmetry intertwiner as a regular multiplier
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

variable {𝒵} {f : 𝒵.evolution.stateSpace A →L[ℂ] 𝒵.evolution.stateSpace B}

namespace Equivariant

variable (hf : 𝒵.Equivariant f)
include hf

theorem exists_ketMap (V : Obj) :
    ∃ T : bordisms.HSHom partitionFunction V A →L[ℂ] bordisms.HSHom partitionFunction V B, ∀ x,
      𝒵.pairKet V B (T x) = 𝒵.gradedTensor.amplify (kets.bar V) f (𝒵.pairKet V A x) := by
  choose t ht using fun x : bordisms.HSHom partitionFunction V A => (hf.pairKet_mem x : ∃ y,
    𝒵.pairKet V B y = 𝒵.gradedTensor.amplify (kets.bar V) f (𝒵.pairKet V A x))
  change ∀ x, 𝒵.pairKet V B (t x) = 𝒵.gradedTensor.amplify (kets.bar V) f (𝒵.pairKet V A x) at ht
  let T : bordisms.HSHom partitionFunction V A →ₗ[ℂ] bordisms.HSHom partitionFunction V B := {
    toFun := t
    map_add' := fun x y => (𝒵.pairKet V B).injective (by simp only [map_add, ht])
    map_smul' := fun c x => (𝒵.pairKet V B).injective (by simp only [RingHom.id_apply,
      map_smul, ht]) }
  have h (x : bordisms.HSHom partitionFunction V A) : ‖T x‖ ≤ ‖f‖ * ‖x‖ := by
    change ‖t x‖ ≤ _
    rw [← (𝒵.pairKet V B).norm_map, ht]
    exact (𝒵.gradedTensor.amplify_bound _ f _).trans (by rw [LinearIsometry.norm_map])
  exact ⟨T.mkContinuous ‖f‖ h, ht⟩

/-- Postcomposition acts on the completed regular hom spaces with
a common norm bound independent of the auxiliary object. -/
def ketMap : bordisms.LeftFamily partitionFunction A B :=
  fun V => (exists_ketMap hf V).choose

theorem ketMap_spec (x : bordisms.HSHom partitionFunction V A) :
    𝒵.pairKet V B (hf.ketMap V x) = 𝒵.gradedTensor.amplify (kets.bar V) f (𝒵.pairKet V A x) :=
  (exists_ketMap hf V).choose_spec x

theorem ketMap_bound (V : Obj) : ‖hf.ketMap V‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← (𝒵.pairKet V B).norm_map, hf.ketMap_spec]
  exact (𝒵.gradedTensor.amplify_bound _ f _).trans (by rw [LinearIsometry.norm_map])

theorem ketMap_action (x : bordisms.HSHom partitionFunction V A) :
    (𝒵.presentation V B).action (hf.ketMap V x) =
      f.comp ((𝒵.presentation V A).action x) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left f,
    (𝒵.presentation V B).action_matrix_coeff, (𝒵.presentation V A).action_matrix_coeff]
  change inner ℂ (𝒵.gradedTensor.pure B (kets.bar V) y (𝒵.𝒯 V z))
      (𝒵.pairKet V B (hf.ketMap V x)) =
    inner ℂ (𝒵.gradedTensor.pure A (kets.bar V) (f.adjoint y) (𝒵.𝒯 V z)) (𝒵.pairKet V A x)
  rw [hf.ketMap_spec, 𝒵.gradedTensor.inner_amplify_pure]

theorem inBicommutant : InBicommutant partitionFunction identities.traceFolds hf.ketMap := by
  refine (inBicommutant_iff partitionFunction identities.traceFolds cylinders).mpr ⟨⟨‖f‖,hf.ketMap_bound⟩, ?_⟩
  intro Y V k x
  change hf.ketMap Y (compose partitionFunction identities.traceFolds Y V A x k) =
    compose partitionFunction identities.traceFolds Y V B (hf.ketMap V x) k
  apply (𝒵.presentation Y B).action_injective
  rw [hf.ketMap_action, EuclideanEvolution.action_compose identities.traceFolds 𝒵.presentation,
    EuclideanEvolution.action_compose identities.traceFolds 𝒵.presentation, hf.ketMap_action]
  rfl

theorem lift_eq : EuclideanEvolution.lift 𝒵.presentation hf.inBicommutant = f := by
  refine (EuclideanEvolution.lift_unique 𝒵.presentation hf.inBicommutant f ?_).symm
  intro g x
  rw [hf.ketMap_action, EuclideanEvolution.HomKetData.action_ket]
  rfl

end Equivariant

theorem equivariant_lift {leftFamily : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction identities.traceFolds leftFamily) :
    𝒵.Equivariant (EuclideanEvolution.lift 𝒵.presentation hT) := by
  intro g x
  have e := EuclideanEvolution.lift_natural_of_op_natural 𝒵.presentation 𝒵.presentation
    (fun A => 𝒵.action A g) identities.traceFolds (fun _ _ u =>
      ContinuousLinearMap.ext (𝒵.evolution.symmetry_intertwines_op 𝒵.gradedTensor.constraints g u)) hT
  exact (DFunLike.congr_fun e x).symm

/-- Fullness and faithfulness on the original boundary objects. -/
theorem equivariant_iff :
    𝒵.Equivariant f ↔ ∃! T : vNHom partitionFunction identities.traceFolds A B,
      EuclideanEvolution.lift 𝒵.presentation T.property = f := by
  constructor
  · intro h
    refine ⟨⟨_,h.inBicommutant⟩,h.lift_eq,?_⟩
    intro T hT
    exact Subtype.ext ((EuclideanEvolution.lift_eq_iff 𝒵.presentation T.property h.inBicommutant).mp
      (hT.trans h.lift_eq.symm))
  · rintro ⟨T,rfl,_⟩
    exact equivariant_lift T.property

end Wormholes.TracePairingData.Realization
