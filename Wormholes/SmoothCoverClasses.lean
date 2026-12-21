module

public import Wormholes.SmoothCoverWithBoundaryLifts

/-!
# A finite discrete space of transport data on each fixed compact base
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable
universe v w

variable {B : Set M} {h : Classified B} {u : Reference h} {m : Ends B}

namespace CoverWithBoundaryLifts

variable (u : Reference h) (m : Ends B)

/-- Quotient of marked covers by their transport coordinates. The converse
to invariance under isomorphisms is proved in the classification theorem. -/
def Classes := Quotient (Setoid.ker (fun X : CoverWithBoundaryLifts.{v} u m => X.coordinates))

variable {u m}

def toClass (X : CoverWithBoundaryLifts.{v} u m) : Classes.{v} u m :=
  Quotient.mk (Setoid.ker (fun X : CoverWithBoundaryLifts.{v} u m => X.coordinates)) X

theorem class_surjective :
    Function.Surjective (fun X : CoverWithBoundaryLifts.{v} u m => X.toClass) := by
  intro x
  exact Quotient.exists_rep x

theorem class_eq {X Y : CoverWithBoundaryLifts.{v} u m} :
    X.toClass = Y.toClass ↔ X.coordinates = Y.coordinates :=
  by
    unfold toClass
    exact ⟨fun he => Quotient.exact he,fun he => Quotient.sound he⟩

def readClass : Classes.{v} u m → (B → FrameLifts) × (ClosedPart B → ℤˣ) :=
  Quotient.lift (fun X : CoverWithBoundaryLifts.{v} u m => X.coordinates) (fun _ _ e => e)

@[simp] theorem readClass_toClass (X : CoverWithBoundaryLifts.{v} u m) :
    readClass X.toClass = X.coordinates := rfl

theorem readClass_injective :
    Function.Injective (readClass (u := u) (m := m) : Classes.{v} u m → _) := by
  intro x y
  obtain ⟨X,rfl⟩ := class_surjective x
  obtain ⟨Y,rfl⟩ := class_surjective y
  exact class_eq.mpr

instance [Finite B] [Finite (ClosedPart B)] : Finite (Classes.{v} u m) :=
  Finite.of_injective _ readClass_injective

instance : TopologicalSpace (Classes.{v} u m) := ⊥
instance : DiscreteTopology (Classes.{v} u m) := ⟨rfl⟩

theorem separable [Finite B] [Finite (ClosedPart B)] :
    TopologicalSpace.SeparableSpace (Classes.{v} u m) := inferInstance

theorem manifold_separable [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M]
    (u : Reference (classified M)) (m : Ends ((𝓡∂ 1).boundary M)) :
    TopologicalSpace.SeparableSpace (Classes.{v} u m) := by
  let := boundary_finite M
  let := finite_closed_parts ((𝓡∂ 1).boundary M)
  exact separable

end CoverWithBoundaryLifts

end Wormholes.SmoothOne
