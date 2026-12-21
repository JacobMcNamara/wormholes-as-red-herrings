module

public import SuperHilbert.CoefficientSystem
public import Wormholes.InvariantStates
public import Wormholes.PairTwist

/-!
# The boundary representations generate the symmetry coefficients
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

/-- The strongly continuous representations belonging to all boundaries. -/
def unitaryAction (A : Obj) : 𝒵.Aut →* (𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace A) :=
  (𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).operatorHom A

theorem unitaryAction_apply (A : Obj) (g : 𝒵.Aut) (x : 𝒵.evolution.stateSpace A) :
    𝒵.unitaryAction A g x = 𝒵.action A g x := rfl

theorem coefficients : SuperHilbert.CoefficientSystem 𝒵.evolution.stateSpace 𝒵.unitaryAction where
  continuous A x := (𝒵.evolution.symmetrySystem 𝒵.gradedTensor.constraints).continuous_operator_apply A x
  separates := by
    intro g k hg
    by_contra! e
    apply hg
    apply Subtype.ext
    funext A
    apply LinearIsometryEquiv.ext
    intro x
    apply ext_inner_left ℂ
    exact fun y => e A y x
  one := by
    refine ⟨spatial.empty, 𝒵.evolution.one, 𝒵.evolution.one, fun g => ?_⟩
    rw [𝒵.unitaryAction_apply, 𝒵.evolution.symmetry_fixes_one, inner_self_eq_norm_sq_to_K,
      𝒵.evolution.norm_one]
    simp
  mul A B x y z w := by
    refine ⟨disjointUnion.obj A B, 𝒵.gradedTensor.pure A B x z, 𝒵.gradedTensor.pure A B y w, fun g => ?_⟩
    have h : 𝒵.unitaryAction (disjointUnion.obj A B) g (𝒵.gradedTensor.pure A B y w) =
        𝒵.gradedTensor.pure A B (𝒵.unitaryAction A g y) (𝒵.unitaryAction B g w) :=
      𝒵.evolution.symmetry_preserves_tensor 𝒵.gradedTensor.constraints g (A,B) y w
    rw [h, 𝒵.gradedTensor.pure_inner]
  conj A x y := by
    refine ⟨kets.bar A,𝒵.𝒯 A x,𝒵.𝒯 A y,fun g => ?_⟩
    rw [𝒵.unitaryAction_apply, 𝒵.unitaryAction_apply, 𝒵.symmetry_𝒯,
      𝒵.inner_𝒯]
    exact (inner_conj_symm _ _).symm

end Wormholes.TracePairingData.Realization
