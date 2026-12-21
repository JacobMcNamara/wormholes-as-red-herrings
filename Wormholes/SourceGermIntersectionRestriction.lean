module

public import Wormholes.SourceGermCommonNeighborhood
public import Wormholes.SourceGermChart

/-!
# Restricting the two regions along a common boundary

When the images of the two arms land in smaller subsets the same
ambient representatives still exhibit their meeting. In particular
two subsets of one 𝓧-manifold meet along their intersection.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {S D : sources.GermRep}
  {M : sources.XManifold} {K U V : Set M.base.space}

private theorem maps_to_of_rep {f : (germs sources).obj S ⟶ (germs sources).obj (onSet M K)}
    {r : D ⟶ S} {p : D ⟶ onSet M K} (hp : (germs sources).map r ≫ f = (germs sources).map p)
    (hu : ∀ z, (point f z).val ∈ U) : MapsTo p.arrow.base.toFun D.carrier U := by
  intro z hz
  have h := hu ⟨r.arrow.base z,r.valid hz⟩
  have he := point_of_rep f r p hp ⟨z,hz⟩
  exact (congrArg (fun x => x.val ∈ U) he).mp h

theorem Meet.restrict_targets {f g : (germs sources).obj S ⟶ (germs sources).obj (onSet M K)}
    (h : Meet f g) (u : U ⊆ K) (v : V ⊆ K)
    (hu : ∀ z, (point f z).val ∈ U) (hv : ∀ z, (point g z).val ∈ V) :
    ∃ (s : (germs sources).obj S ⟶ (germs sources).obj (onSet M U))
      (t : (germs sources).obj S ⟶ (germs sources).obj (onSet M V)),
        s ≫ sub M u = f ∧ t ≫ sub M v = g ∧ Meet s t := by
  obtain ⟨D,r,hr,p,q,hp,hq,hm⟩ := h
  let a : D ⟶ onSet M U := ⟨p.arrow,maps_to_of_rep hp hu⟩
  let b : D ⟶ onSet M V := ⟨q.arrow,maps_to_of_rep hq hv⟩
  have ea : a ≫ enlarge M u = p := hom_ext (Category.comp_id p.arrow)
  have eb : b ≫ enlarge M v = q := hom_ext (Category.comp_id q.arrow)
  let := shrink_iso r hr
  refine ⟨inv ((germs sources).map r) ≫ (germs sources).map a,
    inv ((germs sources).map r) ≫ (germs sources).map b,?_,?_,D,r,hr,a,b,
    IsIso.hom_inv_id_assoc _ _,IsIso.hom_inv_id_assoc _ _,fun z ha hb => hm z (u ha) (v hb)⟩
  · rw [sub,Category.assoc,← Functor.map_comp,ea,← hp,IsIso.inv_hom_id_assoc]
  · rw [sub,Category.assoc,← Functor.map_comp,eb,← hq,IsIso.inv_hom_id_assoc]

theorem meet_inter (M : sources.XManifold) (U V : Set M.base.space) :
    Meet (sub M (inter_subset_left : U ∩ V ⊆ U)) (sub M (inter_subset_right : U ∩ V ⊆ V)) := by
  refine ⟨onSet M (U ∩ V),𝟙 _,(shrink sources).id_mem _,enlarge M inter_subset_left,
    enlarge M inter_subset_right,?_,?_,fun _ hu hv => ⟨hu,hv⟩⟩
  · rw [(germs sources).map_id,Category.id_comp]
    rfl
  · rw [(germs sources).map_id,Category.id_comp]
    rfl

end Wormholes.Source.SmoothStack.GermRep
