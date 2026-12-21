module

public import Wormholes.SmoothMatchingBoundary
public import Wormholes.SmoothSewExistence

/-!
# Existence and positivity of overlaps at any fixed marked boundary
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open scoped ComplexOrder
open PinPoint PinPair PinPair.Stable IntervalDiagram
universe u v w
namespace Preparation
variable {α : Type w} (P R : Preparation.{u,v,w} α)

variable [Finite α]

theorem exists_overlap (h : P.boundaryPoint = R.boundaryPoint) :
    ∃ Z, P.Overlap R Z := by
  refine Space.exists_sewn _ (joins_ready P.diagram.dag R.diagram).separated ?_
  intro s hs
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
  exact fits_middle P R x (congrFun h x)

/-- Every pair of preparations at a fixed boundary has an overlap.
All choices give the same Gram matrix, with the full closed value. -/
theorem reflection_at_boundary {ι : Type*} (A : ι → Preparation.{u,v,w} α)
    (hm : ∀ i j, (A i).boundaryPoint = (A j).boundaryPoint) :
    ∃ Z : ι → ι → Space.{u,v,w} (DoubleNames α),
      (∀ i j, Overlap (A i) (A j) (Z i j)) ∧
      (∀ i j, IsEmpty (Z i j).boundary) ∧
      (gramMatrix Z).PosSemidef ∧
      ∀ Z' : ι → ι → Space.{u,v,w} (DoubleNames α),
        (∀ i j, Overlap (A i) (A j) (Z' i j)) → gramMatrix Z' = gramMatrix Z := by
  choose Z hZ using fun i j => exists_overlap (A i) (A j) (hm i j)
  refine ⟨Z,hZ,fun i j => (hZ i j).closed,posSemidef A Z hZ,?_⟩
  intro Z' hZ'
  ext i j
  exact (hZ' i j).well_defined (hZ i j)

end Preparation

end Wormholes.SmoothOne
