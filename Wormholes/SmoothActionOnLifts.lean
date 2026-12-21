module

public import Wormholes.SmoothDiagramMap

/-!
# The action of point isomorphisms on lifts in the cover
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPoint.Stable PinPair PinPair.Stable

variable {E : Type*} [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    (hp : IsQuotientCoveringMap π FrameLifts) {B : Set M}

open SignModel

namespace BoundaryLifts
variable {h : Classified B} {u : Reference h} {frameAxes : FrameAxes E}
    {m n p : Ends B} (l : BoundaryLifts π frameAxes u m)

theorem ext_lift {l k : BoundaryLifts π frameAxes u m} (he : ∀ x, l.lift x = k.lift x) : l = k := by
  cases l
  cases k
  congr 1
  exact funext he

/-- Act on each lift by an arbitrary lift of the requested pair of axis changes. -/
def relabel (hi : n.input = m.input) (w : B → ℤˣ) : BoundaryLifts π frameAxes u n where
  lift x := frameRelabel hp (realize (signedIso (m.pointData x) (n.pointData x) (w x))) (l.lift x)
  axes x := by
    rw [frameRelabel_val,frameAxes.equiv,l.axes,project_realize,Reference.flags,Reference.flags,hi]
    simp only
    congr 1
    · generalize (m.pointData x).negativeNormal = a
      generalize (n.pointData x).negativeNormal = b
      cases a <;> cases b <;> cases m.input x <;> cases u.side x <;> rfl
    · generalize (m.pointData x).negativeGauge = a
      generalize (n.pointData x).negativeGauge = b
      cases a <;> cases b <;> rfl

theorem relabel_id : l.relabel hp rfl (fun _ => 1) = l := by
  apply ext_lift
  intro x
  simp [relabel]

theorem relabel_comp (hi : n.input = m.input) (hj : p.input = n.input) (s t : B → ℤˣ) :
    (l.relabel hp hi s).relabel hp hj t = l.relabel hp (hj.trans hi) (fun x => t x * s x) := by
  apply ext_lift
  intro x
  simp only [relabel,← frameRelabel_mul,← realize_comp,signedIso_comp]

theorem relabel_injective (hi : n.input = m.input) :
    Function.Injective (l.relabel hp hi) := by
  intro s t he
  funext x
  have eq := congrArg (fun z : BoundaryLifts π frameAxes u n => (z.lift x).val) he
  apply (signedIso (m.pointData x) (n.pointData x)).injective
  apply realize_injective
  exact hp.isCancelSMul.right_cancel _ _ (l.lift x).val eq

theorem relabel_onto (hi : n.input = m.input) (k : BoundaryLifts π frameAxes u n) :
    ∃! s, l.relabel hp hi s = k := by
  have he (x : B) : ∃ s, frameRelabel hp
      (realize (signedIso (m.pointData x) (n.pointData x) s)) (l.lift x) = k.lift x := by
    obtain ⟨q,hq⟩ := hp.exists_toPermFiber_eq (l.lift x) (k.lift x)
    change frameRelabel hp q (l.lift x) = k.lift x at hq
    have he := k.axes x
    rw [← hq,frameRelabel_val,frameAxes.equiv,l.axes,Reference.flags,Reference.flags,hi] at he
    have hproj : project q = ((m.pointData x).negativeNormal ^^ (n.pointData x).negativeNormal,(m.pointData
      x).negativeGauge ^^ (n.pointData x).negativeGauge) := by
      have hh := congrArg Prod.fst he
      have hv := congrArg Prod.snd he
      simp only at hh hv
      apply Prod.ext <;> simp only
      · revert hh
        generalize (project q).1 = r
        generalize (m.pointData x).negativeNormal = a
        generalize (n.pointData x).negativeNormal = b
        generalize m.input x = c
        generalize u.side x = d
        revert r a b c d
        decide
      · revert hv
        generalize (project q).2 = r
        generalize (m.pointData x).negativeGauge = a
        generalize (n.pointData x).negativeGauge = b
        revert r a b
        decide
    obtain ⟨f,hf,_⟩ := (realize_iff (m.pointData x) (n.pointData x) _).mpr hproj
    obtain ⟨s,rfl⟩ := (signedIso _ _).surjective f
    exact ⟨s,by rw [hf,hq]⟩
  choose s hs using he
  have heq : l.relabel hp hi s = k := ext_lift hs
  exact ⟨s,heq,fun t ht => l.relabel_injective hp hi (ht.trans heq.symm)⟩

theorem relabel_diagram [Finite (ClosedPart B)] (hi : n.input = m.input) (w : B → ℤˣ) :
    (l.relabel hp hi w).diagram hp =
      (l.diagram hp).transport ⟨Equiv.refl B,w⟩ := by
  exact l.signed_map_diagram hp hp (l.relabel hp hi w)
    (Homeomorph.refl M) (Homeomorph.refl E) (Set.image_id B)
    (fun _ _ => rfl) (fun _ => rfl) w (fun y => congrFun hi y) (fun _ => rfl)

end BoundaryLifts

end Wormholes.SmoothOne
