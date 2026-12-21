module

public import Wormholes.SpatialBordismUnion
public import Wormholes.SpatialOutwardSwap

/-!
# Symmetry of disjoint union on bordisms

Exchanging the two factors in a coproduct of regions interchanges
the boundary identifications by the symmetry of disjoint union.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.Realization

open CategoryTheory ComponentMaps

universe w u v e h i j

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor : RegionIndex ⥤ Boundary.{w} Component}
  {componentFunctor : Component ⥤ E} {regionData : Realization boundaryFunctor componentFunctor}
    {unionData : Union boundaryFunctor}

theorem Unions.symmetric (hu : regionData.Unions unionData) : unionData.Symmetric := by
  intro X Y
  obtain ⟨p,i,hi⟩ := hu X Y
  obtain ⟨q,j,hj⟩ := hu Y X
  obtain ⟨u,⟨ul,ur⟩,_⟩ := p.universal q.rightMap q.leftMap
  obtain ⟨v,⟨vl,vr⟩,_⟩ := q.universal p.rightMap p.leftMap
  let e : p.apex ≅ q.apex := ⟨u,v,by
    apply p.ext <;> simp only [← Category.assoc, ul, ur, vl, vr, Category.comp_id],by
    apply q.ext <;> simp only [← Category.assoc, vl, vr, ul, ur, Category.comp_id]⟩
  have hx : regionData.RepresentsOutgoing (present (unionData.join X Y) (unionData.compare X Y))
      (join componentFunctor (post componentFunctor (regionData.boundaryMaps X) q.rightMap)
        (post componentFunctor (regionData.boundaryMaps Y) q.leftMap)) := by
    refine ⟨_,_,i ≪≫ e,rfl,?_⟩
    change post componentFunctor (pull componentFunctor (unionData.compare X Y) (regionData.boundaryMaps
      (unionData.join X Y))) (i.hom ≫ u) = _
    rw [post_comp,hi,post_join,← post_comp,← post_comp,ul,ur]
  have hy : regionData.RepresentsOutgoing (present (unionData.join Y X)
      (Boundary.swap (boundaryFunctor.obj X) (boundaryFunctor.obj Y) ≫ unionData.compare Y X))
      (join componentFunctor (post componentFunctor (regionData.boundaryMaps X) q.rightMap)
        (post componentFunctor (regionData.boundaryMaps Y) q.leftMap)) := by
    refine ⟨_,_,j,rfl,?_⟩
    rw [pull_comp,post_pull,hj,pull_swap]
  exact present_eq.mp (hx.eq hy)

end Wormholes.Spatial.Germ.Outward.Realization
