module

public import Wormholes.SpatialGluingThreeRegions
public import Wormholes.SpatialGluing

/-!
# Associativity of composition

The two successive gluings of three regions have the same
universal property. Their canonical isomorphism preserves the
maps from the two outer boundaries. A change of the outgoing
identification can be made before or after gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderGluing

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component}
  {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow : ForgetArrowOfTime hermitianData
    componentFunctor} (h : regionData.ClosedUnderGluing forgetArrow)
  {A B U V : Boundary.{w} Component}

theorem assoc (f : BordismIsoClass boundaryFunctor hermitianData U V) (g : BordismIsoClass boundaryFunctor
    hermitianData B U) (x : BordismIsoClass boundaryFunctor hermitianData A B) :
    h.compose (h.compose f g) x = h.compose f (h.compose g x) := by
  obtain ⟨M, a, b, hx⟩ := regionData.exists_bordismRepresentative forgetArrow x
  obtain ⟨N, c, d, hg⟩ := regionData.exists_bordismRepresentative forgetArrow g
  obtain ⟨Q, e, z, hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  obtain ⟨p, hp⟩ := (h.isComposite g x).on_boundaryMaps hx hg
  obtain ⟨q, hq⟩ := (h.isComposite f (h.compose g x)).on_boundaryMaps hp hf
  obtain ⟨r, hr⟩ := (h.isComposite f g).on_boundaryMaps hg hf
  obtain ⟨s, hs⟩ := (h.isComposite (h.compose f g) x).on_boundaryMaps hx hr
  obtain ⟨α, hl, hr'⟩ := p.associate q r s
  symm
  refine hq.iso hs α ?_ ?_
  · rw [← post_comp, ← post_comp, ← Category.assoc, hl]
  · rw [← post_comp, hr', post_comp]

theorem outgoing (u : U ⟶ V) (f : BordismIsoClass boundaryFunctor hermitianData B U)
    (g : BordismIsoClass boundaryFunctor hermitianData A B) :
    h.compose (relabelOutgoing hermitianData u f) g = relabelOutgoing hermitianData u (h.compose f g) := by
  obtain ⟨M, a, b, hg⟩ := regionData.exists_bordismRepresentative forgetArrow g
  obtain ⟨N, c, d, hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  obtain ⟨p, hp⟩ := (h.isComposite f g).on_boundaryMaps hg hf
  have hu : pull componentFunctor u (pull componentFunctor (inv u) d) = d := by
    rw [← pull_comp, IsIso.hom_inv_id, pull_id]
  have h' := (h.isComposite (relabelOutgoing hermitianData u f) g).on_cone hg (hf.relabelOutgoing u _ hu) p
  apply h'.eq
  apply hp.relabelOutgoing
  rw [← post_pull, hu]

end Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderGluing
