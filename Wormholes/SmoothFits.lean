module

public import Wormholes.SmoothNamed

/-!
# Identifying the remaining boundary points after gluing
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable SignModel

namespace Space
universe u v w
variable {α : Type w} {X Y : Space.{u,v,w} α} {s : SignedEndpointPair α}

def Fits (X : Space α) (s : SignedEndpointPair α) : Prop :=
  ∃ a b : X.boundary, X.names a = s.leftEndpoint ∧ X.names b = s.rightEndpoint ∧
    X.ends.pointData a = X.ends.pointData b ∧ X.ends.input a = false ∧ X.ends.input b = true

theorem Fits.can (h : X.Fits s) : X.gluingData.CanGlue s := by
  obtain ⟨a,b,ha,hb,_,ho,hi⟩ := h
  refine ⟨?_,(X.active _).mpr ⟨a,ha⟩,(X.active _).mpr ⟨b,hb⟩⟩
  intro he
  have e := X.names.injective (ha.trans (he.trans hb.symm))
  simp [e,hi] at ho

theorem Step.fits (D : Step X Y) : X.Fits D.seam :=
  ⟨D.outgoing,D.incoming,rfl,rfl,D.lifts.port,D.lifts.out,D.lifts.incoming⟩

theorem Step.keep (D : Step X Y) (a : X.boundary) (ha : D.seam.Away (X.names a)) :
    ∃ b : Y.boundary, D.glue.boundaryEmbedding b = a ∧ Y.names b = X.names a := by
  obtain ⟨b,hb⟩ := (D.glue.keep a).mpr
    ⟨fun e => ha.1 (congrArg X.names e),fun e => ha.2 (congrArg X.names e)⟩
  refine ⟨b,hb,?_⟩
  rw [← D.names]
  exact congrArg X.names hb

theorem Step.preserve (D : Step X Y) (h : X.Fits s) (he : D.seam.Sep s) : Y.Fits s := by
  obtain ⟨a,b,ha,hb,hm,ho,hi⟩ := h
  obtain ⟨a',ha',ea⟩ := D.keep a (ha.symm ▸ he.1)
  obtain ⟨b',hb',eb⟩ := D.keep b (hb.symm ▸ he.2)
  exact ⟨a',b',ea.trans ha,eb.trans hb,by rw [D.lifts.pointData,D.lifts.pointData,ha',hb',hm],
    by rw [D.lifts.input,ha',ho],by rw [D.lifts.input,hb',hi]⟩

end Space

end Wormholes.SmoothOne
