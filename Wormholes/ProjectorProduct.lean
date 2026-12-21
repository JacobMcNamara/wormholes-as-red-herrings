module

public import Wormholes.ProductLaws
public import Wormholes.Projectors

/-!
# Tensor products of regular double-commutant projections

The double-commutant product preserves projections, subprojections, and
orthogonality. When both factors are represented by completed Hilbert arrows,
their product is represented by the completed tensor, with multiplicative
squared Hilbert norm. A single represented factor also gives the corresponding
mixed action formula, without asserting that the whole product is represented.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.TensorData.PartialComposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C E X Y : Obj}
  {disjointUnion : bordisms.TensorData} (L : disjointUnion.PartialComposition)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup) (gluing : L.Gluing)

@[simp]
theorem product_zero_left (leftFamily₁ : bordisms.LeftFamily partitionFunction C E) :
    L.product partitionFunction (0 : bordisms.LeftFamily partitionFunction A B) leftFamily₁ = 0 := by
  unfold product
  rw [L.legL_zero]
  rfl

@[simp]
theorem product_zero_right (leftFamily₂ : bordisms.LeftFamily partitionFunction A B) :
    L.product partitionFunction leftFamily₂ (0 : bordisms.LeftFamily partitionFunction C E) = 0 := by
  unfold product
  rw [L.legR_zero]
  funext X
  ext x
  simp

include cylinders gluing in
/-- The product of two actual double-commutant projections is a projection. -/
theorem product_isProjector {leftFamily₂ : bordisms.LeftFamily partitionFunction A A} {leftFamily₁ :
    bordisms.LeftFamily partitionFunction B B}
    (hp : IsProjector partitionFunction traceFolds leftFamily₂) (hq : IsProjector partitionFunction traceFolds
      leftFamily₁) :
    IsProjector partitionFunction traceFolds (L.product partitionFunction leftFamily₂ leftFamily₁) := by
  have hTT : (fun X => (leftFamily₂ X).comp (leftFamily₂ X)) = leftFamily₂ :=
    funext fun X => ContinuousLinearMap.ext (hp.idem X)
  have hUU : (fun X => (leftFamily₁ X).comp (leftFamily₁ X)) = leftFamily₁ :=
    funext fun X => ContinuousLinearMap.ext (hq.idem X)
  have hTself : leftFamilyAdjoint partitionFunction leftFamily₂ = leftFamily₂ := funext hp.self
  have hUself : leftFamilyAdjoint partitionFunction leftFamily₁ = leftFamily₁ := funext hq.self
  refine ⟨L.product_inBicommutant partitionFunction traceFolds cylinders gluing hp.mem hq.mem, ?_, ?_⟩
  · intro X x
    have h := L.product_comp partitionFunction traceFolds cylinders gluing leftFamily₂ leftFamily₁ hp.mem hq.mem
    rw [hTT, hUU] at h
    exact congrArg (fun leftFamily₃ : bordisms.LeftFamily partitionFunction (disjointUnion.obj A B)
      (disjointUnion.obj A B) => leftFamily₃ X x) h.symm
  · intro X
    have h := L.product_adjoint partitionFunction traceFolds cylinders gluing hp.mem hq.mem
    rw [hTself, hUself] at h
    exact congrFun h.symm X

include cylinders gluing in
/-- The subprojection relation is preserved in both tensor factors. Only
the two double-commutant memberships needed by the product law are required. -/
theorem product_under {leftFamily₂ leftFamily₂' : bordisms.LeftFamily partitionFunction A A}
    {leftFamily₁ leftFamily₁' : bordisms.LeftFamily partitionFunction B B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₂) (hU' : InBicommutant partitionFunction
      traceFolds leftFamily₁')
    (hp : Under leftFamily₂ leftFamily₂') (hq : Under leftFamily₁ leftFamily₁') :
    Under (L.product partitionFunction leftFamily₂ leftFamily₁) (L.product partitionFunction leftFamily₂'
      leftFamily₁') := by
  have hTT : (fun X => (leftFamily₂' X).comp (leftFamily₂ X)) = leftFamily₂ :=
    funext fun X => ContinuousLinearMap.ext (hp X)
  have hUU : (fun X => (leftFamily₁' X).comp (leftFamily₁ X)) = leftFamily₁ :=
    funext fun X => ContinuousLinearMap.ext (hq X)
  have h := L.product_comp partitionFunction traceFolds cylinders gluing leftFamily₂' leftFamily₁ hT hU'
  rw [hTT, hUU] at h
  intro X x
  exact congrArg (fun leftFamily₃ : bordisms.LeftFamily partitionFunction (disjointUnion.obj A B)
    (disjointUnion.obj A B) => leftFamily₃ X x) h.symm

include cylinders gluing in
/-- Orthogonality in the left tensor leg forces orthogonality of products. -/
theorem product_orthogonal_left {leftFamily₂ leftFamily₂' : bordisms.LeftFamily partitionFunction A A}
    {leftFamily₁ leftFamily₁' : bordisms.LeftFamily partitionFunction B B}
      (hT' : InBicommutant partitionFunction traceFolds leftFamily₂') (hU : InBicommutant partitionFunction
      traceFolds leftFamily₁)
    (hp : Orthogonal leftFamily₂ leftFamily₂') : Orthogonal (L.product partitionFunction leftFamily₂
      leftFamily₁) (L.product partitionFunction leftFamily₂' leftFamily₁') := by
  have hTT : (fun X => (leftFamily₂ X).comp (leftFamily₂' X)) = 0 :=
    funext fun X => ContinuousLinearMap.ext (hp X)
  have h := L.product_comp partitionFunction traceFolds cylinders gluing leftFamily₂ leftFamily₁' hT' hU
  rw [hTT, L.product_zero_left] at h
  intro X x
  exact congrArg (fun leftFamily₃ : bordisms.LeftFamily partitionFunction (disjointUnion.obj A B)
    (disjointUnion.obj A B) => leftFamily₃ X x) h.symm

include cylinders gluing in
/-- Orthogonality in the right tensor leg forces orthogonality of products. -/
theorem product_orthogonal_right {leftFamily₂ leftFamily₂' : bordisms.LeftFamily partitionFunction A A}
    {leftFamily₁ leftFamily₁' : bordisms.LeftFamily partitionFunction B B}
      (hT' : InBicommutant partitionFunction traceFolds leftFamily₂') (hU : InBicommutant partitionFunction
      traceFolds leftFamily₁)
    (hq : Orthogonal leftFamily₁ leftFamily₁') : Orthogonal (L.product partitionFunction leftFamily₂
      leftFamily₁) (L.product partitionFunction leftFamily₂' leftFamily₁') := by
  have hUU : (fun X => (leftFamily₁ X).comp (leftFamily₁' X)) = 0 :=
    funext fun X => ContinuousLinearMap.ext (hq X)
  have h := L.product_comp partitionFunction traceFolds cylinders gluing leftFamily₂ leftFamily₁' hT' hU
  rw [hUU, L.product_zero_right] at h
  intro X x
  exact congrArg (fun leftFamily₃ : bordisms.LeftFamily partitionFunction (disjointUnion.obj A B)
    (disjointUnion.obj A B) => leftFamily₃ X x) h.symm

include cylinders gluing in
/-- It suffices for either tensor leg to be orthogonal. -/
theorem product_orthogonal {leftFamily₂ leftFamily₂' : bordisms.LeftFamily partitionFunction A A}
    {leftFamily₁ leftFamily₁' : bordisms.LeftFamily partitionFunction B B}
      (hT' : InBicommutant partitionFunction traceFolds leftFamily₂') (hU : InBicommutant partitionFunction
      traceFolds leftFamily₁)
    (h : Orthogonal leftFamily₂ leftFamily₂' ∨ Orthogonal leftFamily₁ leftFamily₁') :
    Orthogonal (L.product partitionFunction leftFamily₂ leftFamily₁)
      (L.product partitionFunction leftFamily₂' leftFamily₁') :=
  h.elim (L.product_orthogonal_left partitionFunction traceFolds cylinders gluing hT' hU)
    (L.product_orthogonal_right partitionFunction traceFolds cylinders gluing hT' hU)

include cylinders gluing in
/-- Mixed action when the left multiplier has a Hilbert representative. -/
theorem product_regular_left {leftFamily₁ : bordisms.LeftFamily partitionFunction C E}
    (hU : InBicommutant partitionFunction traceFolds leftFamily₁)
    (f : bordisms.HSHom partitionFunction A B) (a : bordisms.HSHom partitionFunction X A)
      (b : bordisms.HSHom partitionFunction Y C) :
    L.product partitionFunction (regularL partitionFunction traceFolds f) leftFamily₁ (disjointUnion.obj X Y)
      (disjointUnion.tensor partitionFunction X A Y C a b) =
      disjointUnion.tensor partitionFunction X B Y E (compose partitionFunction traceFolds X A B f a)
        (leftFamily₁ Y b) :=
  L.product_tensor partitionFunction traceFolds cylinders gluing (regularL_inBicommutant partitionFunction
    traceFolds f) hU a b

include cylinders gluing in
/-- Mixed action when the right multiplier has a Hilbert representative. -/
theorem product_regular_right {leftFamily₂ : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₂)
    (g : bordisms.HSHom partitionFunction C E) (a : bordisms.HSHom partitionFunction X A)
      (b : bordisms.HSHom partitionFunction Y C) :
    L.product partitionFunction leftFamily₂ (regularL partitionFunction traceFolds g) (disjointUnion.obj X Y)
      (disjointUnion.tensor partitionFunction X A Y C a b) =
      disjointUnion.tensor partitionFunction X B Y E (leftFamily₂ X a)
        (compose partitionFunction traceFolds Y C E g b) :=
  L.product_tensor partitionFunction traceFolds cylinders gluing hT (regularL_inBicommutant partitionFunction
    traceFolds g) a b

include gluing in
/-- Given Hilbert representatives of both factors, their completed tensor
is a representative of the multiplier product. -/
theorem product_represented {leftFamily₂ : bordisms.LeftFamily partitionFunction A A} {leftFamily₁ :
    bordisms.LeftFamily partitionFunction B B}
    (a : bordisms.HSHom partitionFunction A A) (b : bordisms.HSHom partitionFunction B B)
    (ha : regularL partitionFunction traceFolds a = leftFamily₂) (hb : regularL partitionFunction traceFolds
      b = leftFamily₁) :
    regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction A A B B a b) =
      L.product partitionFunction leftFamily₂ leftFamily₁ := by
  rw [← ha, ← hb, L.product_regular partitionFunction traceFolds gluing]

/-- The Hilbert squared norm of the tensor representative multiplies. -/
theorem tensor_representative_norm_sq (a : bordisms.HSHom partitionFunction A A)
    (b : bordisms.HSHom partitionFunction B B) :
    ‖disjointUnion.tensor partitionFunction A A B B a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [disjointUnion.tensor_norm, mul_pow]

include cylinders gluing in
/-- Every Hilbert representative of the multiplier product has the same
multiplicative squared norm, by faithfulness of regular multiplication. -/
theorem product_representative_norm_sq {leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
    {leftFamily₁ : bordisms.LeftFamily partitionFunction B B} (a : bordisms.HSHom partitionFunction A A)
      (b : bordisms.HSHom partitionFunction B B)
    (c : bordisms.HSHom partitionFunction (disjointUnion.obj A B) (disjointUnion.obj A B))
    (ha : regularL partitionFunction traceFolds a = leftFamily₂) (hb : regularL partitionFunction traceFolds
      b = leftFamily₁)
    (hc : regularL partitionFunction traceFolds c = L.product partitionFunction leftFamily₂ leftFamily₁) :
    ‖c‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have heq : c = disjointUnion.tensor partitionFunction A A B B a b := by
    apply regularL_injective partitionFunction traceFolds cylinders
    exact hc.trans (L.product_represented partitionFunction traceFolds gluing a b ha hb).symm
  rw [heq, disjointUnion.tensor_norm, mul_pow]

end Wormholes.TracePairingData.TensorData.PartialComposition
