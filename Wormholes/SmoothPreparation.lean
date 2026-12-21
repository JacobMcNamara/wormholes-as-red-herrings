module

public import Wormholes.SmoothNamed
public import Wormholes.SmoothSpaceDagger
public import Wormholes.IntervalGramFactorization

/-!
# Named preparations and their reflected copies
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable SignModel
open IntervalDiagram
universe u v w

/-- A marked preparation described without reference to any scalar product. -/
structure Preparation (α : Type w) where
  space : Space.{u,v,w} (Empty ⊕ α)
  allNames : Function.Surjective space.names
  out : ∀ x, space.ends.input x = false

namespace Preparation
variable {α : Type w} (P : Preparation.{u,v,w} α)

def diagram : IntervalBordism Empty α := P.space.named P.allNames

def adjoint : Space (α ⊕ Empty) := P.space.dagger.rename (Equiv.sumComm Empty α)

theorem adjoint_gluingData : P.adjoint.gluingData = P.diagram.dag.gluingData := by
  rw [adjoint,Space.rename_gluingData,Space.dagger_gluingData]
  rfl

theorem adjoint_names : Function.Surjective P.adjoint.names := by
  intro x
  obtain ⟨y,rfl⟩ := (Equiv.sumComm Empty α).surjective x
  obtain ⟨z,rfl⟩ := P.allNames y
  exact ⟨z,rfl⟩

theorem incoming (x : P.adjoint.boundary) : P.adjoint.ends.input x = true := by
  change (!(P.space.ends.input x)) = true
  exact congrArg Bool.not (P.out x)

variable [Finite α]

/-- The phase of a marked preparation depends only on its own diagram
and the fixed boundary. The formula also covers an empty family. -/
def phase : ℤ := (gram_rank (α := α)).choose P.diagram

theorem pairing (R : Preparation α) :
    gram P.diagram R.diagram = P.phase * R.phase :=
  (gram_rank (α := α)).choose_spec P.diagram R.diagram

theorem phase_sq : P.phase * P.phase = 1 := by rw [← P.pairing P,gram_self]

theorem exhaust (x : (Empty ⊕ α) ⊕ (α ⊕ Empty)) :
    ∃ s ∈ joins Empty α Empty, ¬s.Away x := by
  by_contra! hn
  obtain ⟨j,_⟩ := (outer_range x).mp hn
  exact isEmptyElim j

end Preparation

end Wormholes.SmoothOne
