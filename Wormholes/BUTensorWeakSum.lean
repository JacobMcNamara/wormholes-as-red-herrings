module

public import Wormholes.BUTensorNormal
public import Wormholes.BUWeakSum

/-!
# Tensoring weak-star sums of supported arrows

Linearity identifies the finite partial sums. Separate normality then
passes to the weak-star limit in either tensor factor, without assuming
the family countable or the partial sums bounded in norm.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)
  {X X' Y Y' : CBU.{w} bordisms partitionFunction traceFolds} {ι : Type*}

def tensorMapLinearLeft (g : Y ⟶ Y') :
    (X ⟶ X') →ₗ[ℂ] (tensor partialComposition cylinders gluing X Y ⟶ tensor partialComposition cylinders
      gluing X' Y') where
  toFun f := tensorMap partialComposition cylinders gluing f g
  map_add' f f' := tensorMap_add_left partialComposition cylinders gluing f f' g
  map_smul' c f := tensorMap_smul_left partialComposition cylinders gluing c f g

def tensorMapLinearRight (f : X ⟶ X') :
    (Y ⟶ Y') →ₗ[ℂ] (tensor partialComposition cylinders gluing X Y ⟶ tensor partialComposition cylinders
      gluing X' Y') where
  toFun g := tensorMap partialComposition cylinders gluing f g
  map_add' g g' := tensorMap_add_right partialComposition cylinders gluing f g g'
  map_smul' c g := tensorMap_smul_right partialComposition cylinders gluing c f g

@[simp] theorem tensorMap_zero_left (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing (0 : X ⟶ X') g = 0 :=
  map_zero (tensorMapLinearLeft partialComposition cylinders gluing (X := X) (X' := X') g)

@[simp] theorem tensorMap_zero_right (f : X ⟶ X') :
    tensorMap partialComposition cylinders gluing f (0 : Y ⟶ Y') = 0 :=
  map_zero (tensorMapLinearRight partialComposition cylinders gluing (Y := Y) (Y' := Y') f)

theorem tensorMap_sum_left (f : ι → (X ⟶ X')) (g : Y ⟶ Y') (s : Finset ι) :
    tensorMap partialComposition cylinders gluing (∑ i ∈ s, f i) g = ∑ i ∈ s, tensorMap partialComposition
      cylinders gluing (f i) g :=
  map_sum (tensorMapLinearLeft partialComposition cylinders gluing g) f s

theorem tensorMap_sum_right (f : X ⟶ X') (g : ι → (Y ⟶ Y')) (s : Finset ι) :
    tensorMap partialComposition cylinders gluing f (∑ i ∈ s, g i) = ∑ i ∈ s, tensorMap partialComposition
      cylinders gluing f (g i) :=
  map_sum (tensorMapLinearRight partialComposition cylinders gluing f) g s

theorem hasSum_weak_iff_weak_sum {f : ι → (X ⟶ X')} {f₀ : X ⟶ X'} :
    HasSum (fun i => weak (f i)) (weak f₀) ↔
      Tendsto (fun s : Finset ι => weak (∑ i ∈ s, f i)) atTop (𝓝 (weak f₀)) := by
  have he (s : Finset ι) : weak (∑ i ∈ s, f i) = ∑ i ∈ s, weak (f i) :=
    map_sum (weakLinear X X') f s
  simp_rw [he]
  rfl

theorem hasSum_tensorMap_left (g : Y ⟶ Y') {f : ι → (X ⟶ X')} {f₀ : X ⟶ X'}
    (hf : HasSum (fun i => weak (f i)) (weak f₀)) :
    HasSum (fun i => weak (tensorMap partialComposition cylinders gluing (f i) g))
      (weak (tensorMap partialComposition cylinders gluing f₀ g)) := by
  apply hasSum_weak_iff_weak_sum.mpr
  simpa only [tensorMap_sum_left] using
    tendsto_tensorMap_left partialComposition cylinders gluing g (hasSum_weak_iff_weak_sum.mp hf)

theorem hasSum_tensorMap_right (f : X ⟶ X') {g : ι → (Y ⟶ Y')} {g₀ : Y ⟶ Y'}
    (hg : HasSum (fun i => weak (g i)) (weak g₀)) :
    HasSum (fun i => weak (tensorMap partialComposition cylinders gluing f (g i)))
      (weak (tensorMap partialComposition cylinders gluing f g₀)) := by
  apply hasSum_weak_iff_weak_sum.mpr
  simpa only [tensorMap_sum_right] using
    tendsto_tensorMap_right partialComposition cylinders gluing f (hasSum_weak_iff_weak_sum.mp hg)

end Wormholes.TracePairingData.CBU
