module

public import Wormholes.SpatialGluingAlongUnion
public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialGluing

/-!
# Disjoint union commutes with composition of bordisms

The coproduct of the two pushouts gives the pushout for the
disjoint union. Its outer boundary maps agree componentwise.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderGluing

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor}
  {A B X U V Y : Boundary.{w} Component} {regionData : Realization boundaryFunctor componentFunctor}
    {unionData : Union boundaryFunctor}
  (h : regionData.ClosedUnderGluing forgetArrow) (hw : regionData.Unions unionData)

include hw in
theorem interchange (g : BordismIsoClass boundaryFunctor hermitianData B X)
    (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (k : BordismIsoClass boundaryFunctor hermitianData V Y) (i : BordismIsoClass boundaryFunctor hermitianData
      U V) :
    unionData.tensor hermitianData (h.compose g f) (h.compose k i) = h.compose (unionData.tensor hermitianData
      g k) (unionData.tensor hermitianData f i) := by
  obtain ⟨_,_,_,_,_,_,x,hf,hg,hx⟩ := h.isComposite g f
  obtain ⟨_,_,_,_,_,_,y,hi,hk,hy⟩ := h.isComposite k i
  obtain ⟨p,hp⟩ := hw.tensor hf hi
  obtain ⟨q,hq⟩ := hw.tensor hg hk
  obtain ⟨r,hr⟩ := hw.tensor hx hy
  have ht := (h.isComposite (unionData.tensor hermitianData g k) (unionData.tensor hermitianData f i)).on_cone
    hp hq (x.pair y p q r)
  simp only [post_join, ← post_comp, BoundaryPushout.pair_ll, BoundaryPushout.pair_lr, BoundaryPushout.pair_rl,
    BoundaryPushout.pair_rr] at ht hr
  exact hr.eq ht

end Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderGluing
