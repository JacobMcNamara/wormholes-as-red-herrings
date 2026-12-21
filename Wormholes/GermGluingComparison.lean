module

public import Wormholes.GermGluingPushout
public import Wormholes.SpatialGluing

/-!
# A pushout gives the composite of two bordisms

Use the boundary identifications on the two regions and their
union. It suffices that the maps from the components of the common
boundary jointly determine every map out of that boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor}
  {regionData : Realization boundaryFunctor componentFunctor} {A B X : Boundary.{w} Component}
  {f : BordismIsoClass boundaryFunctor hermitianData A B} {g : BordismIsoClass boundaryFunctor hermitianData
    B X} {z : BordismIsoClass boundaryFunctor hermitianData A X}
  {M N Q T : E} {x : T ⟶ M} {y : T ⟶ N} {l : M ⟶ Q} {r : N ⟶ Q}
  {u : ComponentMaps componentFunctor A M} {v : ComponentMaps componentFunctor X N}

theorem isComposite_of_pushout (h : IsPushout x y l r) (a : ComponentMaps componentFunctor B T)
    (ha : ∀ {Z : E} {m n : T ⟶ Z}, post componentFunctor a m = post componentFunctor a n → m = n)
    (hf : regionData.Represents forgetArrow f u (post componentFunctor a x))
      (hg : regionData.Represents forgetArrow g (post componentFunctor a y) v)
    (hz : regionData.Represents forgetArrow z (post componentFunctor u l) (post componentFunctor v r)) :
      regionData.IsComposite forgetArrow g f z :=
  ⟨M,N,u,post componentFunctor a x,post componentFunctor a y,v,BoundaryPushout.ofPushout h a ha,hf,hg,hz⟩

theorem ClosedUnderGluing.compose_of_pushout (s : regionData.ClosedUnderGluing forgetArrow)
    (h : IsPushout x y l r) (a : ComponentMaps componentFunctor B T)
    (ha : ∀ {Z : E} {m n : T ⟶ Z}, post componentFunctor a m = post componentFunctor a n → m = n)
    (hf : regionData.Represents forgetArrow f u (post componentFunctor a x))
      (hg : regionData.Represents forgetArrow g (post componentFunctor a y) v)
    (hz : regionData.Represents forgetArrow z (post componentFunctor u l) (post componentFunctor v r)) :
      s.compose g f = z :=
  s.compose_eq_iff.mpr (isComposite_of_pushout h a ha hf hg hz)

end Wormholes.Spatial.Germ.Outward.Realization
