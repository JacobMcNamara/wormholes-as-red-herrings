module

public import Wormholes.SpatialSupertraceComposition
public import Wormholes.SpatialSupertracePair
public import Wormholes.SpatialSupertrace
public import Wormholes.SpatialGluing
public import Wormholes.SpatialBordismUnion

/-!
# Cyclicity of the super-trace

For f : A ⟶ B and g : B ⟶ A, obtaining str_Bord(g ∘ f) and
str_Bord(f ∘ g) amounts to imposing the same identifications
along A and B in opposite orders. The proof also compares the
super-trace after interchanging two boundary components.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderSupertrace

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component}
  {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow : ForgetArrowOfTime hermitianData
    componentFunctor}
  (τ : regionData.ClosedUnderSupertrace forgetArrow) (h : regionData.ClosedUnderGluing forgetArrow)
  {A B : Boundary.{w} Component}

private theorem glued_boundaryMaps {M N : E} {f : BordismIsoClass boundaryFunctor hermitianData A B}
    {g : BordismIsoClass boundaryFunctor hermitianData B A}
    {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
      {c : ComponentMaps componentFunctor B N} {d : ComponentMaps componentFunctor A N}
    (hf : regionData.Represents forgetArrow f a b) (hg : regionData.Represents forgetArrow g c d) :
    ∃ p : BoundaryPushout (join componentFunctor b a) (join componentFunctor c d),
      regionData.Represents forgetArrow (τ.supertrace (h.compose g f)) (nil componentFunctor p.apex)
        (nil componentFunctor p.apex) := by
  obtain ⟨p, hp⟩ := (h.isComposite g f).on_boundaryMaps hf hg
  obtain ⟨q, hq⟩ := (τ.isSupertrace (h.compose g f)).on_boundaryMaps hp
  exact ⟨p.close q, hq⟩

theorem cyclic (f : BordismIsoClass boundaryFunctor hermitianData A B)
    (g : BordismIsoClass boundaryFunctor hermitianData B A) :
    τ.supertrace (h.compose g f) = τ.supertrace (h.compose f g) := by
  obtain ⟨M, a, b, hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  obtain ⟨N, c, d, hg⟩ := regionData.exists_bordismRepresentative forgetArrow g
  obtain ⟨p, hp⟩ := τ.glued_boundaryMaps h hf hg
  obtain ⟨q, hq⟩ := τ.glued_boundaryMaps h hg hf
  let q' : BoundaryPushout (join componentFunctor b a) (join componentFunctor c d) := q.flip.replace (by
    intro T u v
    simp only [post_join, join_eq]
    exact and_comm)
  obtain ⟨i, _⟩ := p.comparison q'
  exact hp.iso hq i (post_nil _) (post_nil _)

theorem cross {unionData : Union boundaryFunctor} (hw : regionData.Unions unionData)
    (f g : BordismIsoClass boundaryFunctor hermitianData A A) :
    τ.supertrace (relabelIncoming hermitianData (Boundary.swap A A) (unionData.tensor hermitianData f g)) =
      τ.supertrace (h.compose f g) := by
  obtain ⟨M, a, b, hf⟩ := regionData.exists_bordismRepresentative forgetArrow f
  obtain ⟨N, c, d, hg⟩ := regionData.exists_bordismRepresentative forgetArrow g
  obtain ⟨p, hp⟩ := hw.tensor hf hg
  have hx := hp.relabelIncoming (Boundary.swap A A) _ (pull_swap componentFunctor _ _)
  obtain ⟨q, hq⟩ := (τ.isSupertrace _).on_boundaryMaps hx
  obtain ⟨r, hr⟩ := τ.glued_boundaryMaps h hf hg
  obtain ⟨i, _⟩ := (BoundaryCoequalizer.cross p q).comparison r
  rw [τ.cyclic h g f]
  exact hq.iso hr i (post_nil _) (post_nil _)

end Wormholes.Spatial.Germ.Outward.Realization.ClosedUnderSupertrace
