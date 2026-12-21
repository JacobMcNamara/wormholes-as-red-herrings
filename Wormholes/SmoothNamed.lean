module

public import Wormholes.SmoothSequence
public import Wormholes.IntervalComposition

/-!
# Renaming the boundary and passing to a fully named diagram
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable SignModel

namespace Space
universe u v w
variable {α β : Type*}

variable (X : Space α)

/-- Rename boundary points by a bijection of the available names. -/
def rename (e : α ≃ β) : Space β := { X with names := X.names.trans e.toEmbedding }

theorem rename_gluingData (e : α ≃ β) :
    (X.rename e).gluingData = X.gluingData.transport (Signed.withPositiveSigns e) := by
  change (X.boundaryLifts.diagram X.cover).gluingData.pad (X.names.trans e.toEmbedding) = _
  rw [← IntervalGluingData.pad_comp,IntervalGluingData.pad_equiv]
  rfl

/-- An unglued boundary, with no unused names. -/
def named (h : Function.Surjective X.names) : IntervalDiagram α where
  gluingData := X.gluingData
  valid := X.valid
  full x := (X.active x).mpr (h x)

theorem named_gluingData (h : Function.Surjective X.names) : (X.named h).gluingData = X.gluingData := rfl

theorem isEmpty_of_inactive (h : ∀ x, X.gluingData.mate x = x) : IsEmpty X.boundary :=
  ⟨fun x => (X.active _).mpr ⟨x,rfl⟩ (h _)⟩

/-- A geometric realization of a set of seams, allowing all orders. -/
def Sewn {α : Type w} (X : Space.{u,v,w} α) (S : Finset (SignedEndpointPair α)) (Y : Space.{u,v,w} α) : Prop :=
  ∃ L, Sequence X L Y ∧ ∀ s, s ∈ S ↔ s ∈ L

namespace Sewn
variable {α : Type w} {X Y : Space.{u,v,w} α} {S : Finset (SignedEndpointPair α)} (h : Sewn X S Y)

include h

theorem gluingData_eq : Y.gluingData = X.gluingData.glue S := by
  obtain ⟨_,hh,hs⟩ := h
  exact hh.glue_eq hs

theorem seq_active (x : α) :
    x ∈ Set.range Y.names ↔ (∀ s ∈ S, s.Away x) ∧ x ∈ Set.range X.names := by
  obtain ⟨L,hh,hs⟩ := h
  rw [← Y.active,← X.active,hh.gluingData_eq,hh.batch.result_active]
  simp only [hs]

theorem exhaust (he : ∀ x, ∃ s ∈ S, ¬s.Away x) : IsEmpty Y.boundary := by
  apply Y.isEmpty_of_inactive
  intro x
  by_contra hn
  obtain ⟨s,hs,hs'⟩ := he x
  exact hs' (((h.seq_active x).mp ((Y.active _).mp hn)).1 s hs)

theorem independent {Z : Space.{u,v,w} α} (k : Sewn X S Z) : Y.gluingData = Z.gluingData :=
  h.gluingData_eq.trans k.gluingData_eq.symm

theorem value_eq : Y.amplitude = Circles.ζ (X.gluingData.glue S).closed := by
  rw [Y.amplitude_eq,h.gluingData_eq]

end Sewn
end Space

end Wormholes.SmoothOne
