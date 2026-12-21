module

public import Wormholes.SmoothFrameTransport
public import Wormholes.SmoothLoopTransportBase

/-!
# Naturality of quaternion transport and existence of sections

A continuous equivariant map over a base map carries the lift of a path
to a lift of the image path. A commuting pair of homeomorphisms also
transports continuous sections over any subspace of the base.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open PinPoint.Stable

variable {E E' M N : Type*}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace M] [TopologicalSpace N]
  {π : E → M} {π' : E' → N}

section Paths

variable [MulAction FrameLifts E] [MulAction FrameLifts E']
  (hp : IsQuotientCoveringMap π FrameLifts) (hp' : IsQuotientCoveringMap π' FrameLifts)
  {x y : M} {x' y' : N}

/-- Naturality for arbitrary presentations of the image path and its two endpoint lifts. -/
theorem frameTransport_natural (f : M → N) (g : E → E') (hg : Continuous g)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z)
    (hπ : ∀ z, π' (g z) = f (π z)) (γ : Path x y) (δ : Path x' y')
    (hpath : f ∘ γ = δ)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (a' : π' ⁻¹' {x'}) (b' : π' ⁻¹' {y'})
    (ha : g a.val = a'.val) (hb : g b.val = b'.val) :
    frameTransport hp' δ a' b' = frameTransport hp γ a b := by
  let Γ := hp.isCoveringMap.liftPath γ a.val (γ.source.trans a.property.symm)
  have hl : π ∘ Γ = γ := hp.isCoveringMap.liftPath_lifts _ _ _
  apply frameTransport_of_lift hp' δ a' b' _ ⟨g ∘ Γ, hg.comp Γ.continuous⟩
  · funext s
    exact (hπ (Γ s)).trans ((congrArg f (congrFun hl s)).trans (congrFun hpath s))
  · exact (congrArg g (hp.isCoveringMap.liftPath_zero _ _ _)).trans ha
  · change g (Γ 1) = _
    rw [show Γ 1 = _ from frameTransport_lift_endpoint hp γ a b, he, hb]

/-- Naturality with independent changes of the two endpoint lifts. -/
theorem frameTransport_natural_relabel (f : M → N) (g : E → E') (hg : Continuous g)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z)
    (hπ : ∀ z, π' (g z) = f (π z)) (γ : Path x y) (δ : Path x' y')
    (hpath : f ∘ γ = δ)
    (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) (a' : π' ⁻¹' {x'}) (b' : π' ⁻¹' {y'})
    (r s : FrameLifts) (ha : a'.val = r • g a.val) (hb : b'.val = s • g b.val) :
    frameTransport hp' δ a' b' = s * frameTransport hp γ a b * r⁻¹ := by
  have h := frameTransport_natural hp hp' f g hg he hπ γ δ hpath a b
    (frameRelabel hp' r⁻¹ a') (frameRelabel hp' s⁻¹ b') (by simp [ha]) (by simp [hb])
  rw [frameTransport_relabel] at h
  rw [← h]
  group

/-- The canonical image of a path, with the image lifts on both ends. -/
theorem frameTransport_map (f : M → N) (g : E → E') (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z)
    (hπ : ∀ z, π' (g z) = f (π z))
    (γ : Path x y) (a : π ⁻¹' {x}) (b : π ⁻¹' {y}) :
    frameTransport hp' (γ.map hf) ⟨g a.val, (hπ _).trans (congrArg f a.property)⟩
      ⟨g b.val, (hπ _).trans (congrArg f b.property)⟩ = frameTransport hp γ a b :=
  frameTransport_natural hp hp' f g hg he hπ γ (γ.map hf) rfl a b _ _ rfl rfl

end Paths

/-- Existence of a continuous section is invariant under isomorphism of spaces over
the base. Here no covering or group action hypotheses are required. -/
theorem hasSection_image_iff (f : M ≃ₜ N) (g : E ≃ₜ E')
    (hπ : ∀ z, π' (g z) = f (π z)) (S : Set M) :
    HasSection π S ↔ HasSection π' (f '' S) := by
  constructor
  · rintro ⟨s, hs⟩
    have hmem (y : f '' S) : f.symm y.val ∈ S := by
      obtain ⟨x, hx, he⟩ := y.property
      rwa [← he, f.symm_apply_apply]
    let pull : C(f '' S, S) := ⟨fun y => ⟨f.symm y.val, hmem y⟩,
      (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨⟨fun y => g (s (pull y)), g.continuous.comp (s.continuous.comp pull.continuous)⟩,
      fun y => ?_⟩
    exact (hπ _).trans ((congrArg f (hs (pull y))).trans (f.apply_symm_apply y.val))
  · rintro ⟨s, hs⟩
    let push : C(S, f '' S) := ⟨fun x => ⟨f x.val, x.val, x.property, rfl⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    refine ⟨⟨fun x => g.symm (s (push x)),
      g.symm.continuous.comp (s.continuous.comp push.continuous)⟩, fun x => ?_⟩
    apply f.injective
    change f (π (g.symm (s (push x)))) = _
    rw [← hπ, g.apply_symm_apply, hs]
    rfl

end Wormholes.SmoothOne
