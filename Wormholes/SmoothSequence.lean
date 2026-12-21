module

public import Wormholes.SmoothSpace
public import Wormholes.IntervalConfluence

/-!
# Finite sequences of geometric identifications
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

/-- A single gluing of two named boundary points. The name of every
remaining point is preserved. -/
structure Step (X Y : Space α) where
  outgoing : X.boundary
  incoming : X.boundary
  gluingSign : ℤˣ
  glue : Glue X.boundary Y.boundary outgoing incoming
  lifts : LiftGlue glue X.boundaryLifts Y.boundaryLifts gluingSign
  names : glue.boundaryEmbedding.trans X.names = Y.names

namespace Step
variable {X Y : Space α} (D : Step X Y)

def seam : SignedEndpointPair α := ⟨X.names D.outgoing, X.names D.incoming,D.gluingSign⟩

theorem can : X.gluingData.CanGlue D.seam :=
  ⟨fun he => D.glue.ne (X.names.injective he),
    (X.active _).mpr ⟨D.outgoing,rfl⟩,(X.active _).mpr ⟨D.incoming,rfl⟩⟩

theorem gluingData_eq : Y.gluingData = X.gluingData.sew D.seam := by
  have he := congrArg (fun p => IntervalGluingData.pad p X.names) (D.lifts.gluing X.cover Y.cover)
  simp only [IntervalGluingData.pad_comp,D.names,IntervalGluingData.pad_sew] at he
  exact he

theorem survive (i : α) : Y.gluingData.mate i ≠ i ↔ D.seam.Away i ∧ X.gluingData.mate i ≠ i := by
  rw [D.gluingData_eq]
  exact IntervalGluingData.sew_active X.valid D.can _

theorem before {s : SignedEndpointPair α} (hs : Y.gluingData.CanGlue s) : X.gluingData.CanGlue s ∧
    D.seam.Sep s := by
  obtain ⟨hl,hl'⟩ := (D.survive s.leftEndpoint).mp hs.2.1
  obtain ⟨hr,hr'⟩ := (D.survive s.rightEndpoint).mp hs.2.2
  exact ⟨⟨hs.1,hl',hr'⟩,hl,hr⟩

end Step

/-- Each intermediate space carries its own covering and its own boundary lifts.
A consecutive pair is related by a point identification and an equivariant map. -/
inductive Sequence {α : Type w} : Space.{u,v,w} α → List (SignedEndpointPair α) → Space.{u,v,w} α → Prop
  | nil (X) : Sequence X [] X
  | cons {X Y Z : Space.{u,v,w} α} {L : List (SignedEndpointPair α)} (D : Step X Y) :
      Sequence Y L Z → Sequence X (D.seam :: L) Z

namespace Sequence
variable {α : Type w} {X Y : Space.{u,v,w} α} {L : List (SignedEndpointPair α)} (h : Sequence X L Y)

include h

theorem batch : X.gluingData.Batch L := by
  induction h with
  | nil X => exact ⟨X.valid,fun _ h => (List.not_mem_nil h).elim,List.Pairwise.nil⟩
  | @cons X Y Z L D _ ih =>
    refine ⟨X.valid,?_,List.pairwise_cons.mpr ⟨?_,ih.separated⟩⟩
    · intro s hs
      rcases List.mem_cons.mp hs with he|he
      · rw [he]; exact D.can
      · exact (D.before (ih.active _ he)).1
    · exact fun _ hs => (D.before (ih.active _ hs)).2

theorem gluingData_eq : Y.gluingData = X.gluingData.run L := by
  induction h with
  | nil X => rfl
  | cons D _ ih => rw [ih,D.gluingData_eq,IntervalGluingData.run_cons]

theorem glue_eq {S : Finset (SignedEndpointPair α)} (hs : ∀ s, s ∈ S ↔ s ∈ L) :
    Y.gluingData = X.gluingData.glue S := h.gluingData_eq.trans (IntervalGluingData.glue_eq_run h.batch hs).symm

theorem amplitude_eq {S : Finset (SignedEndpointPair α)} (hs : ∀ s, s ∈ S ↔ s ∈ L) :
    Y.amplitude = Circles.ζ (X.gluingData.glue S).closed := by
  rw [Y.amplitude_eq,h.glue_eq hs]

end Sequence
end Space

end Wormholes.SmoothOne
