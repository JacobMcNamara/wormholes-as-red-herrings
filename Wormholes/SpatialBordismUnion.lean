module

public import Wormholes.SpatialBoundaryIdentifications
public import Wormholes.SpatialIncomingDisjointUnion
public import Wormholes.SpatialGluingIso

/-!
# Disjoint union of bordisms and coproducts of regions

If M and N represent bordisms with all boundary components
outgoing, their coproduct represents the disjoint union. For
arbitrary bordisms reorder the components so that the outgoing
ones come first and the duals of the incoming ones come last.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {hermitianData : Boundary.HermitianData Component} {forgetArrow :
    ForgetArrowOfTime hermitianData componentFunctor}
  {A B X Y : Boundary.{w} Component} {M N : E}

/-- The coproduct of two regions represents disjoint union of bordisms. -/
def Unions (regionData : Realization boundaryFunctor componentFunctor) (unionData : Union boundaryFunctor) :
    Prop :=
  ∀ M N : RegionIndex, ∃ (p : UnionCone (regionData.region.obj M) (regionData.region.obj N))
    (i : regionData.region.obj (unionData.join M N) ≅ p.apex),
    post componentFunctor (pull componentFunctor (unionData.compare M N) (regionData.boundaryMaps
      (unionData.join M N))) i.hom =
      join componentFunctor (post componentFunctor (regionData.boundaryMaps M) p.leftMap)
        (post componentFunctor (regionData.boundaryMaps N) p.rightMap)

variable {regionData : Realization boundaryFunctor componentFunctor} {unionData : Union boundaryFunctor}

theorem Unions.pair (h : regionData.Unions unionData) {x : OutgoingIsoClass boundaryFunctor A}
    {y : OutgoingIsoClass boundaryFunctor B}
    {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B N}
      (hx : regionData.RepresentsOutgoing x a) (hy : regionData.RepresentsOutgoing y b) :
    ∃ p : UnionCone M N, regionData.RepresentsOutgoing (unionData.pair x y) (join componentFunctor
      (post componentFunctor a p.leftMap) (post componentFunctor b p.rightMap)) := by
  obtain ⟨P,u,f,rfl,rfl⟩ := hx
  obtain ⟨Q,v,g,rfl,rfl⟩ := hy
  obtain ⟨p,i,hi⟩ := h P Q
  refine ⟨p.rebase f g, unionData.join P Q, Boundary.paired u v ≫ unionData.compare P Q, i, rfl, ?_⟩
  dsimp only [UnionCone.rebase]
  rw [pull_comp, post_pull, hi, pull_pair, ← post_pull, ← post_pull]
  rw [← post_comp, ← post_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

theorem Unions.tensor (h : regionData.Unions unionData) {x : BordismIsoClass boundaryFunctor hermitianData A B}
    {y : BordismIsoClass boundaryFunctor hermitianData X Y}
    {a : ComponentMaps componentFunctor A M} {b : ComponentMaps componentFunctor B M}
      {c : ComponentMaps componentFunctor X N} {d : ComponentMaps componentFunctor Y N}
    (hx : regionData.Represents forgetArrow x a b) (hy : regionData.Represents forgetArrow y c d) :
    ∃ p : UnionCone M N, regionData.Represents forgetArrow (unionData.tensor hermitianData x y)
      (join componentFunctor (post componentFunctor a p.leftMap) (post componentFunctor c p.rightMap))
        (join componentFunctor (post componentFunctor b p.leftMap) (post componentFunctor d p.rightMap)) := by
  unfold Represents at hx hy ⊢
  obtain ⟨p,hp⟩ := h.pair hx hy
  rw [post_join, post_join, forgetArrow.post_incoming, forgetArrow.post_incoming] at hp
  refine ⟨p, hp.relabelBoundary (shuffle hermitianData A B X Y) _ ?_⟩
  rw [shuffle, pull_comp, pull_pair, pull_id]
  erw [forgetArrow.incoming_join, pull_middle]

end Wormholes.Spatial.Germ.Outward.Realization
