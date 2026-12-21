module

public import Wormholes.SpatialGluing

/-!
# Changing the incoming or common boundary identification

For g ∘ f, changing the incoming identification of f changes that
of the composite. Applying the same isomorphism to the outgoing
boundary of f and the incoming boundary of g leaves g ∘ f unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor}
  {A B U V X : Boundary.{w} Component} {M N : E}

def BoundaryPushout.pullback {b : ComponentMaps componentFunctor B M} {c : ComponentMaps componentFunctor B N}
    (p : BoundaryPushout b c) (u : U ⟶ B) : BoundaryPushout (pull componentFunctor u b)
      (pull componentFunctor u c) where
  apex := p.apex
  leftMap := p.leftMap
  rightMap := p.rightMap
  match_ends := by rw [post_pull, post_pull, p.match_ends]
  universal := by
    intro T f g he
    rw [post_pull, post_pull] at he
    exact p.universal f g (pull_injective componentFunctor u he)

namespace Realization.ClosedUnderGluing

variable {regionData : Realization boundaryFunctor componentFunctor}
  (h : regionData.ClosedUnderGluing forgetArrow)

theorem comp_relabel (u : B ⟶ U) (f : BordismIsoClass boundaryFunctor hermitianData B V)
    (g : BordismIsoClass boundaryFunctor hermitianData A B) :
    h.compose (relabelIncoming hermitianData u f) (relabelOutgoing hermitianData u g) = h.compose f g := by
  obtain ⟨M,N,a,b,c,d,p,hg,hf,hz⟩ := h.isComposite f g
  apply h.compose_eq_iff.mpr
  refine ⟨M,N,a,pull componentFunctor (inv u) b,pull componentFunctor (inv u) c,d,p.pullback (inv u),
    hg.relabelOutgoing u _ ?_, hf.relabelIncoming u _ ?_, hz⟩
  · rw [← pull_comp, IsIso.hom_inv_id, pull_id]
  · rw [← pull_comp, IsIso.hom_inv_id, pull_id]

theorem incoming (u : A ⟶ U) (f : BordismIsoClass boundaryFunctor hermitianData B X)
    (g : BordismIsoClass boundaryFunctor hermitianData A B) :
    h.compose f (relabelIncoming hermitianData u g) = relabelIncoming hermitianData u (h.compose f g) := by
  obtain ⟨M,N,a,b,c,d,p,hg,hf,hz⟩ := h.isComposite f g
  apply h.compose_eq_iff.mpr
  refine ⟨M,N,pull componentFunctor (inv u) a,b,c,d,p,hg.relabelIncoming u _ ?_,hf,hz.relabelIncoming u _ ?_⟩
  · rw [← pull_comp, IsIso.hom_inv_id, pull_id]
  · rw [post_pull, ← pull_comp, IsIso.hom_inv_id, pull_id]

end Realization.ClosedUnderGluing

end Wormholes.Spatial.Germ.Outward
