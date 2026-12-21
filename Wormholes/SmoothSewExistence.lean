module

public import Wormholes.SmoothStepConstruction
public import Wormholes.SmoothQuotientGlue
public import Wormholes.SmoothQuotientShape

/-!
# Every compatible finite sewing has a geometric realization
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

theorem Fits.step (h : X.Fits s) :
    ∃ (Y : Space.{u,v,w} α) (D : Step X Y), D.seam = s := by
  have hn := h.can.1
  obtain ⟨a,b,ha,hb,hm,ho,hi⟩ := h
  have hne : a ≠ b := fun h => hn (ha.symm.trans ((congrArg X.names h).trans hb))
  let gluing := TwoPointQuotient.glue X.boundary a b hne
  obtain ⟨Y,D,hD⟩ := step_over gluing (gluing.classified X.shape) s.gluingSign hm ho hi
  exact ⟨Y,D,by rw [hD,ha,hb]⟩

theorem exists_sequence (L : List (SignedEndpointPair α)) (hsep : L.Pairwise SignedEndpointPair.Sep)
    (hf : ∀ s ∈ L, X.Fits s) : ∃ Y, Sequence X L Y := by
  induction L generalizing X with
  | nil => exact ⟨X,.nil X⟩
  | cons s L ih =>
    obtain ⟨Y,D,rfl⟩ := (hf s List.mem_cons_self).step
    obtain ⟨he,ht⟩ := List.pairwise_cons.mp hsep
    obtain ⟨Z,hZ⟩ := ih ht (X := Y)
      (fun t h => D.preserve (hf t (List.mem_cons_of_mem _ h)) (he t h))
    exact ⟨Z,.cons D hZ⟩

theorem exists_sewn (S : Finset (SignedEndpointPair α)) (hsep : S.toList.Pairwise SignedEndpointPair.Sep)
    (hf : ∀ s ∈ S, X.Fits s) : ∃ Y, Sewn X S Y := by
  obtain ⟨Y,hY⟩ := exists_sequence S.toList hsep (X := X)
    (fun s hs => hf s (Finset.mem_toList.mp hs))
  exact ⟨Y,S.toList,hY,fun _ => Finset.mem_toList.symm⟩

end Space

end Wormholes.SmoothOne
