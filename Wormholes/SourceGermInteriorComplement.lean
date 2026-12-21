module

public import Wormholes.SourceGermSplit

/-!
# Interior points away from the second piece of a cover

Suppose the images of two compact regions cover a third region and
the first map is injective. If a point of the first region maps to
the interior of the third outside the image of the second, then it
lies in the interior of the first.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X Y T : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

theorem reflects_interior {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hi : Function.Injective (point i))
    (hc : ∀ t : T.carrier, (∃ x, point i x = t) ∨ (∃ y, point j y = t))
    (x : X.carrier) (hn : (point i x).val ∉ spatialImage j)
    (hu : (point i x).val ∈ interior T.carrier) : x.val ∈ interior X.carrier := by
  obtain ⟨W,s,hs,g,hg,e⟩ := embedding_representative hx i hi
  let V := interior T.carrier ∩ (spatialImage j)ᶜ
  have hv : IsOpen V := isOpen_interior.inter (spatialImage_compact hy j).isClosed.isOpen_compl
  have pre : g.arrow.base.toFun ⁻¹' V ⊆ W.carrier := by
    intro z hz
    have ht : g.arrow.base z ∈ T.carrier := interior_subset hz.1
    rcases hc ⟨g.arrow.base z,ht⟩ with ⟨y,he⟩ | ⟨y,he⟩
    · obtain ⟨w,hw,ew⟩ := hs.2 y.property
      have sy : (⟨s.arrow.base w,s.valid hw⟩ : X.carrier) = y := Subtype.ext ew
      have gw : g.arrow.base w = g.arrow.base z := congrArg Subtype.val
        ((point_of_rep i s g e ⟨w,hw⟩).symm.trans ((congrArg (point i) sy).trans he))
      exact hg gw ▸ hw
    · exact (hz.2 ⟨y,congrArg Subtype.val he⟩).elim
  obtain ⟨z,hz,ez⟩ := hs.2 x.property
  have sz : (⟨s.arrow.base z,s.valid hz⟩ : X.carrier) = x := Subtype.ext ez
  have gz : g.arrow.base z = (point i x).val := congrArg Subtype.val
    ((point_of_rep i s g e ⟨z,hz⟩).symm.trans (congrArg (point i) sz))
  have hi' : z ∈ interior W.carrier :=
    interior_maximal pre (hv.preimage g.arrow.base.continuous)
      (show g.arrow.base z ∈ V from gz.symm ▸ (show (point i x).val ∈ V from ⟨hu,hn⟩))
  exact ez ▸ s.arrow.base.etale.isOpenMap.mapsTo_interior s.valid hi'

end Wormholes.Source.SmoothStack.GermRep
