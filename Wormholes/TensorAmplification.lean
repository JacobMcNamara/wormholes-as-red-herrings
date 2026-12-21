module

public import Wormholes.PureTensorsAndTensorUnitaries
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion

/-!
# Amplification on realized tensor products
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution.Factorization

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup} {disjointUnion : bordisms.TensorData}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders}
    (V : Factorization evolution disjointUnion) {A B : Obj}

open ContinuousLinearMap

/-- Amplification on the outgoing leg of a pair. -/
def amplify (C : Obj) (f : evolution.stateSpace A →L[ℂ] evolution.stateSpace B) :
    evolution.stateSpace (disjointUnion.obj A C) →L[ℂ] evolution.stateSpace (disjointUnion.obj B C) :=
  (V.tensorUnitary B C).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((f.rTensorCompletion (evolution.stateSpace C)).comp
      (V.tensorUnitary A C).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem amplify_apply (C : Obj) (f : evolution.stateSpace A →L[ℂ] evolution.stateSpace B)
    (x : evolution.stateSpace (disjointUnion.obj A C)) :
    V.amplify C f x = V.tensorUnitary B C (f.rTensorCompletion (evolution.stateSpace C)
      ((V.tensorUnitary A C).symm x)) := rfl

theorem amplify_pure (C : Obj) (f : evolution.stateSpace A →L[ℂ] evolution.stateSpace B)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C) :
    V.amplify C f (V.pure A C x y) = V.pure B C (f x) y := by
  rw [amplify_apply, tensorUnitary_symm_pure, HilbertTensor.pure_apply,
    rTensorCompletion_tmul]
  exact V.tensorUnitary_pure _ _ _ _

theorem amplify_bound (C : Obj) (f : evolution.stateSpace A →L[ℂ] evolution.stateSpace B)
    (x : evolution.stateSpace (disjointUnion.obj A C)) :
    ‖V.amplify C f x‖ ≤ ‖f‖ * ‖x‖ := by
  rw [amplify_apply, LinearIsometryEquiv.norm_map]
  refine ((f.rTensorCompletion (evolution.stateSpace C)).le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (norm_rTensorCompletion_le f) (norm_nonneg _)

theorem inner_amplify_pure (C : Obj) (f : evolution.stateSpace A →L[ℂ] evolution.stateSpace B)
    (x : evolution.stateSpace B) (y : evolution.stateSpace C) (z : evolution.stateSpace (disjointUnion.obj
      A C)) :
    inner ℂ (V.pure B C x y) (V.amplify C f z) =
      inner ℂ (V.pure A C (f.adjoint x) y) z := by
  have e : (innerSL ℂ (V.pure B C x y)).comp (V.amplify C f) =
      innerSL ℂ (V.pure A C (f.adjoint x) y) := by
    apply V.ext_on_pure
    intro a c
    simp only [comp_apply, innerSL_apply_apply, amplify_pure, pure_inner,
      adjoint_inner_left]
  exact DFunLike.congr_fun e z

end Wormholes.TracePairingData.EuclideanEvolution.Factorization
