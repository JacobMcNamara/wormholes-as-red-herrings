module

public import Wormholes.SmoothSpace
public import Wormholes.SmoothSumDiagram
public import Wormholes.IntervalEmbeddingUnion
public import Wormholes.SmoothSpaceSumComponents

/-! # Disjoint unions of compact marked spaces -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Space

open Set Topology
open scoped Classical
open PinPoint.Stable PinPair PinPair.Stable SignModel

universe u v w u' v' w'

variable {α : Type w} {β : Type w'}

/-- Disjoint union, allowing the two bases and total spaces to occupy
independent universes. Boundary names retain their summand. -/
def sum (X : Space.{u,v,w} α) (Y : Space.{u',v',w'} β) :
    Space.{max u u', max v v', max w w'} (α ⊕ β) where
  base := X.base ⊕ Y.base
  top := inferInstance
  hausdorff := inferInstance
  compact := inferInstance
  components := finite_components_sum
  boundary := X.boundary.disjSum Y.boundary
  finite := Finite.of_equiv (X.boundary ⊕ Y.boundary) (boundarySumEquiv _ _)
  shape := X.shape.sum Y.shape
  ref := X.ref.sum Y.ref
  ends := sumEnds X.ends Y.ends
  total := X.total ⊕ Y.total
  topE := inferInstance
  act := inferInstance
  π := Sum.map X.π Y.π
  cover := cover_sum X.cover Y.cover
  axes := X.axes.sum Y.axes
  boundaryLifts := X.boundaryLifts.sum Y.boundaryLifts
  names := (boundarySumEquiv X.boundary Y.boundary).symm.toEmbedding.trans
    (Function.Embedding.sumMap X.names Y.names)

@[simp] theorem sum_names (X : Space.{u,v,w} α) (Y : Space.{u',v',w'} β)
    (x : X.boundary ⊕ Y.boundary) :
    (X.sum Y).names (boundarySumEquiv X.boundary Y.boundary x) =
      Sum.map X.names Y.names x := by
  let d := boundarySumEquiv X.boundary Y.boundary
  change Sum.map X.names Y.names (d.symm (d x)) = _
  rw [d.symm_apply_apply]

/-- The complete interval diagram, including inactive names and all closed
components, commutes with disjoint union. -/
theorem sum_gluingData (X : Space.{u,v,w} α) (Y : Space.{u',v',w'} β) :
    (X.sum Y).gluingData = X.gluingData.sum Y.gluingData := by
  let := finite_components_sum (M := X.base) (N := Y.base)
  change ((X.boundaryLifts.sum Y.boundaryLifts).diagram (cover_sum X.cover Y.cover)).gluingData.pad
    ((boundarySumEquiv X.boundary Y.boundary).symm.toEmbedding.trans
      (Function.Embedding.sumMap X.names Y.names)) = _
  rw [BoundaryLifts.sum_diagram, IntervalDiagram.transport_gluingData, IntervalDiagram.sum_gluingData, ← IntervalGluingData.pad_equiv,
    IntervalGluingData.pad_comp]
  have he : (boundarySumEquiv X.boundary Y.boundary).toEmbedding.trans
      ((boundarySumEquiv X.boundary Y.boundary).symm.toEmbedding.trans
        (Function.Embedding.sumMap X.names Y.names)) =
      Function.Embedding.sumMap X.names Y.names := by
    apply Function.Embedding.ext
    exact X.sum_names Y
  rw [he, IntervalGluingData.pad_sum]
  rfl

/-- The closed-component amplitude is multiplicative under disjoint union. -/
theorem sum_amplitude (X : Space.{u,v,w} α) (Y : Space.{u',v',w'} β) :
    (X.sum Y).amplitude = X.amplitude * Y.amplitude := by
  let := finite_components_sum (M := X.base) (N := Y.base)
  change value (X.boundary.disjSum Y.boundary) (Sum.map X.π Y.π) =
    value X.boundary X.π * value Y.boundary Y.π
  exact value_sum

end Wormholes.SmoothOne.Space
