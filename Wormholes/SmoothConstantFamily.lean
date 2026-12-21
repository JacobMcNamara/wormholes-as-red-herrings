module

public import Wormholes.SmoothFamilyWithBoundaryLifts
public import Wormholes.SmoothConstantCover

/-!
# A single marked cover defines a product family over any parameter space
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe v w

variable {B : Set M} {h : Classified B} {u : Reference h} {m : Ends B}

namespace FamilyWithBoundaryLifts
variable (T : Type w) [TopologicalSpace T] (X : CoverWithBoundaryLifts.{v} u m)

def constant : FamilyWithBoundaryLifts.{max v w} T u m :=
  letI := constantAction T X.total
  { total := T × X.total
    π := Prod.map (id : T → T) X.π
    cover := constant_cover T X.cover
    axes := X.axes.constant T
    lift t x := ⟨⟨(t,(X.boundaryLifts.lift x).val),rfl⟩,(X.boundaryLifts.lift x).property⟩
    cont _ := continuous_id.prodMk continuous_const
    flags _ x := X.boundaryLifts.axes x }

theorem constant_isomorphic (t : T) :
    ((constant T X).fiber t).Isomorphic X :=
  ⟨sliceBase t,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

end FamilyWithBoundaryLifts

end Wormholes.SmoothOne
