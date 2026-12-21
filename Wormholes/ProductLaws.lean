module
public import Wormholes.TensorMultipliers
public import Wormholes.PartialActionAlgebra
public import Wormholes.MultiplierProduct

/-!
# The double-commutant tensor bifunctor

The product on arrows is bilinear, respects identity, composition and
adjoint, and acts componentwise on disjoint unions of completed kets.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData.TensorData.PartialComposition
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {A B C E X Y : Obj} {disjointUnion : bordisms.TensorData} (L : disjointUnion.PartialComposition)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)

variable (gluing : L.Gluing) {B' E' : Obj}

theorem product_id (A C : Obj) :
    L.product partitionFunction (fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X A))
      (fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X C)) =
      fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) := by
  unfold product
  rw [legL_id, legR_id]
  rfl

theorem product_add_left (leftFamily₁ leftFamily₁' : bordisms.LeftFamily partitionFunction A B)
    (leftFamily₂ : bordisms.LeftFamily partitionFunction C E) :
    L.product partitionFunction (leftFamily₁ + leftFamily₁') leftFamily₂ = L.product partitionFunction
      leftFamily₁ leftFamily₂ + L.product partitionFunction leftFamily₁' leftFamily₂ := by
  unfold product
  rw [legL_add]
  rfl

theorem product_add_right (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ leftFamily₂' :
    bordisms.LeftFamily partitionFunction C E) :
    L.product partitionFunction leftFamily₁ (leftFamily₂ + leftFamily₂') = L.product partitionFunction
      leftFamily₁ leftFamily₂ + L.product partitionFunction leftFamily₁ leftFamily₂' := by
  unfold product
  rw [legR_add]
  funext X
  ext x
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply, map_add]

theorem product_smul_left (a : ℂ) (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E) :
    L.product partitionFunction (a • leftFamily₁) leftFamily₂ = a • L.product partitionFunction leftFamily₁
      leftFamily₂ := by
  unfold product
  rw [legL_smul]
  rfl

theorem product_smul_right (a : ℂ) (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E) :
    L.product partitionFunction leftFamily₁ (a • leftFamily₂) = a • L.product partitionFunction leftFamily₁
      leftFamily₂ := by
  unfold product
  rw [legR_smul]
  funext X
  ext x
  simp only [Pi.smul_apply, smul_apply, ContinuousLinearMap.comp_apply, map_smul]

include gluing cylinders in
theorem product_comp {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} (leftFamily₁' :
    bordisms.LeftFamily partitionFunction B B')
    (leftFamily₂ : bordisms.LeftFamily partitionFunction C E) {leftFamily₂' :
      bordisms.LeftFamily partitionFunction E E'}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU' : InBicommutant partitionFunction
      traceFolds leftFamily₂') :
    L.product partitionFunction (fun X => (leftFamily₁' X).comp (leftFamily₁ X)) (fun X =>
      (leftFamily₂' X).comp (leftFamily₂ X)) =
      fun X => (L.product partitionFunction leftFamily₁' leftFamily₂' X).comp (L.product partitionFunction
        leftFamily₁ leftFamily₂ X) := by
  unfold product
  rw [legL_comp, legR_comp]
  funext X
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  rw [legs_commute L partitionFunction traceFolds cylinders gluing hT hU']

include gluing cylinders in
theorem product_adjoint {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₂) :
    L.product partitionFunction (leftFamilyAdjoint partitionFunction leftFamily₁)
      (leftFamilyAdjoint partitionFunction leftFamily₂) =
      leftFamilyAdjoint partitionFunction (L.product partitionFunction leftFamily₁ leftFamily₂) := by
  funext X
  ext x
  rw [product, ContinuousLinearMap.comp_apply, legs_commute L partitionFunction traceFolds cylinders gluing
    (inBicommutant_adjoint partitionFunction traceFolds hT) (inBicommutant_adjoint partitionFunction traceFolds
      hU), legR_adjoint, legL_adjoint]
  simp only [leftFamilyAdjoint, product, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply]

include gluing cylinders in
theorem product_tensor {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hU : InBicommutant partitionFunction
      traceFolds leftFamily₂)
    (f : bordisms.HSHom partitionFunction X A) (g : bordisms.HSHom partitionFunction Y C) :
    L.product partitionFunction leftFamily₁ leftFamily₂ (disjointUnion.obj X Y)
      (disjointUnion.tensor partitionFunction X A Y C f g) =
      disjointUnion.tensor partitionFunction X B Y E (leftFamily₁ X f) (leftFamily₂ Y g) := by
  apply regularL_injective partitionFunction traceFolds cylinders
  rw [multiplier_regularL_family partitionFunction traceFolds (L.product_inBicommutant partitionFunction
    traceFolds cylinders gluing hT hU),
    ← L.product_regular partitionFunction traceFolds gluing, ← L.product_regular partitionFunction traceFolds
      gluing,
    multiplier_regularL_family partitionFunction traceFolds hT, multiplier_regularL_family partitionFunction
      traceFolds hU,
    L.product_comp partitionFunction traceFolds cylinders gluing leftFamily₁ (regularL partitionFunction
      traceFolds g) (regularL_inBicommutant partitionFunction traceFolds f) hU]

end Wormholes.TracePairingData.TensorData.PartialComposition
