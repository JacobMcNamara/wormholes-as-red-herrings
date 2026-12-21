module

public import Wormholes.SpatialSupertracePair
public import Wormholes.SpatialSupertrace
public import Wormholes.SpatialGluing
public import Wormholes.SpatialBordismUnion

/-!
# The super-trace of a disjoint union

Gluing the incoming and outgoing components directly gives the
disjoint union of the two super-traces. For boundary ∅ there are
no identifications to impose.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderSupertrace

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor}
  {A B : Boundary.{w} Component} {regionData : Realization boundaryFunctor componentFunctor}
    (τ : regionData.ClosedUnderSupertrace forgetArrow)

theorem supertrace_empty (f : BordismIsoClass boundaryFunctor hermitianData (Boundary.empty Component)
    (Boundary.empty Component)) :
    τ.supertrace f = f := by
  obtain ⟨M,a,b,hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  have ha : a = nil componentFunctor M := funext fun i => PEmpty.elim i
  have hb : b = nil componentFunctor M := funext fun i => PEmpty.elim i
  rw [ha, hb] at hf
  let p : BoundaryCoequalizer (nil.{w} componentFunctor M) (nil componentFunctor M) := {
    apex := M
    map := 𝟙 M
    match_ends := rfl
    universal := by
      intro T u _
      refine ⟨u,Category.id_comp u,?_⟩
      intro z hz
      rwa [Category.id_comp] at hz }
  exact ((τ.isSupertrace f).on_cone hf p).eq hf

theorem supertrace_pair (h : regionData.ClosedUnderGluing forgetArrow) {unionData : Union boundaryFunctor}
    (hw : regionData.Unions unionData)
    (f : BordismIsoClass boundaryFunctor hermitianData A A) (g : BordismIsoClass boundaryFunctor hermitianData
      B B) :
    τ.supertrace (unionData.tensor hermitianData f g) = h.compose (τ.supertrace f) (τ.supertrace g) := by
  obtain ⟨_,_,_,p,hf,hp⟩ := τ.isSupertrace f
  obtain ⟨_,_,_,q,hg,hq⟩ := τ.isSupertrace g
  obtain ⟨u,hu⟩ := hw.tensor hf hg
  obtain ⟨v,_⟩ := hw.tensor hp hq
  have hx := (τ.isSupertrace (unionData.tensor hermitianData f g)).on_cone hu (p.pair q u v)
  let s : BoundaryPushout (nil.{w} componentFunctor q.apex) (nil componentFunctor p.apex) := {
    apex := v.apex
    leftMap := v.rightMap
    rightMap := v.leftMap
    match_ends := by rw [post_nil, post_nil]
    universal := by
      intro T z y _
      obtain ⟨k,⟨kl,kr⟩,hk⟩ := v.universal y z
      exact ⟨k,⟨kr,kl⟩,fun m hm => hk m ⟨hm.2,hm.1⟩⟩ }
  have hy := (h.isComposite (τ.supertrace f) (τ.supertrace g)).on_cone hq hp s
  rw [post_nil, post_nil] at hy
  exact hx.eq hy

end Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderSupertrace
