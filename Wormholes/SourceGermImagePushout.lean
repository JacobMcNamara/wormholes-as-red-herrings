module

public import Wormholes.SourceGermImage
public import Wormholes.SourceGermUnion

/-!
# Gluing along the intersection of two compact regions (§3.1)
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S X Y T : sources.GermRep}

local notation "germOf" => Functor.obj (germs sources)

private theorem union_pushout_of_eq {M : sources.XManifold} {K L W : Set M.base.space}
    (hk : IsCompact K) (hl : IsCompact L) (hu : W = K ∪ L) :
    descentLevel.Square (sub M (inter_subset_left : K ∩ L ⊆ K))
      (sub M (inter_subset_right : K ∩ L ⊆ L))
      (sub M (subset_union_left.trans hu.ge : K ⊆ W))
      (sub M (subset_union_right.trans hu.ge : L ⊆ W)) := by
  subst W
  exact union_square hk hl

/-- Suppose the images cover the target and meet in the image of the
common boundary. A compatible pair of maps of germs then extends
over the union. For an ordinary stack the extension is unique. -/
theorem germGluingSquare_of_images {p : germOf S ⟶ germOf X} {q : germOf S ⟶ germOf Y}
    {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    (e : p ≫ i = q ≫ j) (hs : IsCompact S.carrier)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hi : Function.Injective (point i)) (hj : Function.Injective (point j))
    (hp : Function.Injective (point p))
    (hu : T.carrier = spatialImage i ∪ spatialImage j)
    (hd : spatialImage (p ≫ i) = spatialImage i ∩ spatialImage j) :
    descentLevel.Square p q i j := by
  have hpi : Function.Injective (point (p ≫ i)) := by
    intro x y h
    rw [point_comp, point_comp] at h
    exact hp (hi h)
  have u : spatialImage i ⊆ T.carrier := subset_union_left.trans hu.ge
  have v : spatialImage j ⊆ T.carrier := subset_union_right.trans hu.ge
  obtain ⟨a, ha, _⟩ := image_iso (M := T.ambient) i u hx hi rfl
  obtain ⟨b, hb, _⟩ := image_iso (M := T.ambient) j v hy hj rfl
  obtain ⟨c, hc, _⟩ := image_iso (M := T.ambient) (p ≫ i)
    (inter_subset_left.trans u) hs hpi hd
  have po := union_pushout_of_eq (M := T.ambient)
    (spatialImage_compact hx i) (spatialImage_compact hy j) hu
  refine po.of_iso' c a b (Iso.refl (germOf T)) ?_ ?_ ?_ ?_
  · let _ := sub_mono u
    apply (cancel_mono (sub T.ambient u)).mp
    rw [Category.assoc, sub_comp, hc, Category.assoc, ha]
  · let _ := sub_mono v
    apply (cancel_mono (sub T.ambient v)).mp
    rw [Category.assoc, sub_comp, hc, e, Category.assoc, hb]
  · rw [Iso.refl_hom, Category.comp_id]
    exact ha
  · rw [Iso.refl_hom, Category.comp_id]
    exact hb

end Wormholes.Source.SmoothStack.GermRep
