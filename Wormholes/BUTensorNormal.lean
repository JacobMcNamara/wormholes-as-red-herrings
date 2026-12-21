module

public import Wormholes.BUTensorCorner
public import Wormholes.BUTensorNormalLegs

/-!
# Separate normality of disjoint union

The two actions on the ambient sum are normal by grouping the matrix
coefficients. The projections enter as fixed pre- and postcompositions.
No uniform bound on convergent nets is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Classical Topology

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition) (cylinders :
    bordisms.CylinderSemigroup) (gluing : partialComposition.Gluing)
  {X X' X'' Y Y' Y'' : CBU.{w} bordisms partitionFunction traceFolds}

def tensorι (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    tensor partialComposition cylinders gluing X Y ⟶ inclusion.obj (BUSum.tensor disjointUnion X.ambient
      Y.ambient) :=
  (tensor partialComposition cylinders gluing X Y).ambientι

def tensorπ (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    inclusion.obj (BUSum.tensor disjointUnion X.ambient Y.ambient) ⟶ tensor partialComposition cylinders
      gluing X Y :=
  (tensor partialComposition cylinders gluing X Y).ambientπ

theorem tensorMap_factor (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorMap partialComposition cylinders gluing f g =
      (tensorι partialComposition cylinders gluing X Y) ≫
        (onRight partialComposition cylinders gluing X.ambient g ≫ onLeft partialComposition cylinders gluing
          f Y'.ambient) ≫
          (tensorπ partialComposition cylinders gluing X' Y') := by
  apply hom_ext
  change (tensorMap partialComposition cylinders gluing f g).val =
    (tensor partialComposition cylinders gluing X Y).projector ≫
      (tensorMap partialComposition cylinders gluing f g).val ≫ (tensor partialComposition cylinders gluing
      X' Y').projector
  rw [target_support, source_support]

variable {α : Type*}

theorem normal_tensorMap_left [TopologicalSpace α] {f : α → (X ⟶ X')} (g : Y ⟶ Y')
    (hf : Continuous fun a => weak (f a)) :
    Continuous fun a => weak (tensorMap partialComposition cylinders gluing (f a) g) := by
  simp only [tensorMap_factor partialComposition cylinders gluing]
  have h₁ := normal_onLeft partialComposition cylinders gluing Y'.ambient (f := f) hf
  have h₂ := normal_precomp (onRight partialComposition cylinders gluing X.ambient g)
    (g := fun a => onLeft partialComposition cylinders gluing (f a) Y'.ambient) h₁
  have h₃ := normal_postcomp (tensorπ partialComposition cylinders gluing X' Y')
    (f := fun a => onRight partialComposition cylinders gluing X.ambient g ≫
      onLeft partialComposition cylinders gluing (f a) Y'.ambient) h₂
  exact normal_precomp (tensorι partialComposition cylinders gluing X Y)
    (g := fun a => (onRight partialComposition cylinders gluing X.ambient g ≫
      onLeft partialComposition cylinders gluing (f a) Y'.ambient) ≫
      (tensorπ partialComposition cylinders gluing X' Y')) h₃

theorem normal_tensorMap_right [TopologicalSpace α] (f : X ⟶ X') {g : α → (Y ⟶ Y')}
    (hg : Continuous fun a => weak (g a)) :
    Continuous fun a => weak (tensorMap partialComposition cylinders gluing f (g a)) := by
  simp only [tensorMap_factor partialComposition cylinders gluing]
  have h₁ := normal_onRight partialComposition cylinders gluing X.ambient (g := g) hg
  have h₂ := normal_postcomp (onLeft partialComposition cylinders gluing f Y'.ambient)
    (f := fun a => onRight partialComposition cylinders gluing X.ambient (g a)) h₁
  have h₃ := normal_postcomp (tensorπ partialComposition cylinders gluing X' Y')
    (f := fun a => onRight partialComposition cylinders gluing X.ambient (g a) ≫
      onLeft partialComposition cylinders gluing f Y'.ambient) h₂
  exact normal_precomp (tensorι partialComposition cylinders gluing X Y)
    (g := fun a => (onRight partialComposition cylinders gluing X.ambient (g a) ≫
      onLeft partialComposition cylinders gluing f Y'.ambient) ≫
      (tensorπ partialComposition cylinders gluing X' Y')) h₃

theorem continuous_weak_tensorMap_left (g : Y ⟶ Y') :
    Continuous (fun φ : WeakDual ℂ (Predual X X') => weak (tensorMap partialComposition cylinders gluing
      (fromWeak φ) g)) :=
  normal_tensorMap_left partialComposition cylinders gluing (f := fun φ => fromWeak φ) g
    (by simp only [weak_fromWeak]; exact continuous_id)

theorem continuous_weak_tensorMap_right (f : X ⟶ X') :
    Continuous (fun φ : WeakDual ℂ (Predual Y Y') => weak (tensorMap partialComposition cylinders gluing f
      (fromWeak φ))) :=
  normal_tensorMap_right partialComposition cylinders gluing f (g := fun φ => fromWeak φ)
    (by simp only [weak_fromWeak]; exact continuous_id)

theorem tendsto_tensorMap_left {l : Filter α} {v : α → (X ⟶ X')} {f : X ⟶ X'} (g : Y ⟶ Y')
    (hv : Tendsto (fun a => weak (v a)) l (𝓝 (weak f))) :
    Tendsto (fun a => weak (tensorMap partialComposition cylinders gluing (v a) g)) l (𝓝 (weak
      (tensorMap partialComposition cylinders gluing f g))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (continuous_weak_tensorMap_left partialComposition cylinders gluing g).continuousAt.tendsto.comp hv

theorem tendsto_tensorMap_right {l : Filter α} (f : X ⟶ X') {v : α → (Y ⟶ Y')} {g : Y ⟶ Y'}
    (hv : Tendsto (fun a => weak (v a)) l (𝓝 (weak g))) :
    Tendsto (fun a => weak (tensorMap partialComposition cylinders gluing f (v a))) l (𝓝 (weak
      (tensorMap partialComposition cylinders gluing f g))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (continuous_weak_tensorMap_right partialComposition cylinders gluing f).continuousAt.tendsto.comp hv

end Wormholes.TracePairingData.CBU
