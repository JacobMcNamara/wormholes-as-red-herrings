module

public import Wormholes.GermLifts
public import Wormholes.GermTimeReflection

/-!
# Lifting spatial maps and time reflections on cylinders

A spatial homeomorphism extends by sending the time coordinate t to t or −t.
Both extensions restrict to the original spatial map on the zero slice.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Filter

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

def verticalMap (e : X ≃ₜ Y) : Map (zero X) (zero Y) where
  partialHomeomorph := ((Homeomorph.refl ℝ).prodCongr e).toOpenPartialHomeomorph
  source := Set.subset_univ _
  target := Set.subset_univ _
  maps _ h := h
  back _ h := h

def reflectedMap (e : X ≃ₜ Y) : Map (zero X) (zero Y) :=
  (reflection X).trans (verticalMap e)

theorem verticalMap_apply (e : X ≃ₜ Y) (z : ℝ × X) :
    (verticalMap e).partialHomeomorph z = (z.1, e z.2) := rfl

theorem reflectedMap_apply (e : X ≃ₜ Y) (z : ℝ × X) :
    (reflectedMap e).partialHomeomorph z = (-z.1, e z.2) := rfl

def vertical (e : X ≃ₜ Y) : Arrow (zero X) (zero Y) := Arrow.mk (verticalMap e)

def reflected (e : X ≃ₜ Y) : Arrow (zero X) (zero Y) := Arrow.mk (reflectedMap e)

theorem reflected_trans_reflected (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (reflected e).trans (reflected f) = vertical (e.trans f) := by
  apply Arrow.mk_eq.mpr
  intro x _
  exact Eventually.of_forall fun y => Prod.ext (neg_neg y.1) rfl

theorem vertical_refl (X : Type*) [TopologicalSpace X] :
    vertical (Homeomorph.refl X) = Arrow.refl (zero X) :=
  Arrow.mk_eq.mpr fun _ _ => EventuallyEq.rfl

theorem reflected_refl (X : Type*) [TopologicalSpace X] :
    reflected (Homeomorph.refl X) = Arrow.mk (reflection X) :=
  Arrow.mk_eq.mpr fun _ _ => EventuallyEq.rfl

theorem reflected_onSlice (e : X ≃ₜ Y) (x : X) :
    (reflected e).onSlice (zeroHomeomorph X x) = zeroHomeomorph Y (e x) :=
  Subtype.ext (Prod.ext (neg_zero : -(0 : ℝ) = 0) rfl)

theorem vertical_onSlice (e : X ≃ₜ Y) (x : X) :
    (vertical e).onSlice (zeroHomeomorph X x) = zeroHomeomorph Y (e x) := rfl

def projection (p : X → Y) (hp : Continuous p) : Projection (zero X) (zero Y) where
  proj := Prod.map id p
  maps _ h := h
  cont _ _ := (continuous_id.prodMap hp).continuousAt

theorem projection_locallyInjective (p : X → Y) (hp : Continuous p) (hi : IsLocallyInjective p) :
    IsLocallyInjective (projection p hp).proj := by
  intro z
  obtain ⟨U, ho, hz, hu⟩ := hi z.2
  refine ⟨Prod.snd ⁻¹' U, ho.preimage continuous_snd, hz, ?_⟩
  intro a ha b hb h
  have ht : a.1 = b.1 := congrArg (fun z : ℝ × Y => z.1) h
  have hq : p a.2 = p b.2 := congrArg (fun z : ℝ × Y => z.2) h
  exact Prod.ext ht (hu ha hb hq)

theorem vertical_lifts (p : X → Z) (hp : Continuous p) (q : Y → W) (hq : Continuous q)
    (e : X ≃ₜ Y) (f : Z ≃ₜ W) (h : ∀ x, q (e x) = f (p x)) :
    (vertical e).Lifts (projection p hp) (projection q hq) (vertical f) := by
  apply (Arrow.mk_lifts_iff (verticalMap e) (verticalMap f)).mpr
  intro x _
  exact Eventually.of_forall fun y => Prod.ext rfl (h y.2)

theorem reflected_lifts (p : X → Z) (hp : Continuous p) (q : Y → W) (hq : Continuous q)
    (e : X ≃ₜ Y) (f : Z ≃ₜ W) (h : ∀ x, q (e x) = f (p x)) :
    (reflected e).Lifts (projection p hp) (projection q hq) (reflected f) := by
  apply (Arrow.mk_lifts_iff (reflectedMap e) (reflectedMap f)).mpr
  intro x _
  exact Eventually.of_forall fun y => Prod.ext rfl (h y.2)

end Wormholes.Spatial.Germ.Cylinder
