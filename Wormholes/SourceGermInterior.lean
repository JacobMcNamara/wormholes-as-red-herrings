module

public import Wormholes.SourceGermPoints

/-!
# Interior points of germs of spacetime

A shrinking pulls the interior of the subset of the target back into the
interior of its distinguished subset. The forward map of a representative is
open, so the induced map of germs preserves interior points.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y : sources.GermRep}

theorem point_interior (f : (germs sources).obj X ⟶ (germs sources).obj Y)
    (x : X.carrier) (hx : x.val ∈ interior X.carrier) :
    (point f x).val ∈ interior Y.carrier := by
  obtain ⟨T,s,hs,g,hg⟩ := representative f
  obtain ⟨z,hz,e⟩ := hs.2 x.property
  have h : s.arrow.base.toFun ⁻¹' interior X.carrier ⊆ interior T.carrier :=
    interior_maximal (fun _ hw => mem_of_shrink s hs (interior_subset hw))
      (isOpen_interior.preimage s.arrow.base.continuous)
  have hi : z ∈ interior T.carrier :=
    h (show s.arrow.base z ∈ interior X.carrier from e.symm ▸ hx)
  have he : (⟨s.arrow.base z,s.valid hz⟩ : X.carrier) = x := Subtype.ext e
  rw [← he, point_of_rep f s g hg ⟨z,hz⟩]
  exact g.arrow.base.etale.isOpenMap.mapsTo_interior g.valid hi

theorem interior_iff_of_iso (i : (germs sources).obj X ≅ (germs sources).obj Y) (x : X.carrier) :
    (point i.hom x).val ∈ interior Y.carrier ↔ x.val ∈ interior X.carrier := by
  refine ⟨fun h => ?_, point_interior i.hom x⟩
  have hx := point_interior i.inv (point i.hom x) h
  rwa [← point_comp, i.hom_inv_id, point_id] at hx

end Wormholes.Source.SmoothStack.GermRep
