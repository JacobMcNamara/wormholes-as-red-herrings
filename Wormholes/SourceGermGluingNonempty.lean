module

public import Wormholes.SourceGermGluedRegions
public import Wormholes.SourceJoinExists
public import Wormholes.SourceGermCommonNeighborhood

/-!
# Gluing two compact regions along a nonempty common boundary

The original representatives need neither be defined everywhere nor
be globally injective. The smooth diagram is obtained after restricting
near the common boundary. The stack supplies the 𝓧-structure on the resulting
ambient manifold. All three changes of neighborhood are then inverted.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

theorem GluedRegions.of_images (p : S ⟶ X) (q : S ⟶ Y) (i : X ⟶ T) (j : Y ⟶ T)
    (h : descentLevel.Square ((germFunctor).map p) ((germFunctor).map q) ((germFunctor).map i)
      ((germFunctor).map j))
    (hi : Function.Injective i.arrow.base.toFun) (hj : Function.Injective j.arrow.base.toFun)
    (hu : T.carrier = i.arrow.base.toFun '' X.carrier ∪ j.arrow.base.toFun '' Y.carrier)
    (hd : (p.arrow.base ≫ i.arrow.base).toFun '' S.carrier =
      i.arrow.base.toFun '' X.carrier ∩ j.arrow.base.toFun '' Y.carrier) :
    GluedRegions ((germFunctor).map p) ((germFunctor).map q) ((germFunctor).map i) ((germFunctor).map j) := by
  have a : Function.Injective (point ((germFunctor).map i)) := by
    intro x y he
    rw [point_map,point_map] at he
    exact Subtype.ext (hi (congrArg Subtype.val he))
  have b : Function.Injective (point ((germFunctor).map j)) := by
    intro x y he
    rw [point_map,point_map] at he
    exact Subtype.ext (hj (congrArg Subtype.val he))
  refine ⟨h,a,b,?_,?_⟩
  · intro t
    have ht := hu.subset t.property
    rcases ht with ⟨x,hx,he⟩|⟨y,hy,he⟩
    · exact Or.inl ⟨⟨x,hx⟩,by rw [point_map]; exact Subtype.ext he⟩
    · exact Or.inr ⟨⟨y,hy⟩,by rw [point_map]; exact Subtype.ext he⟩
  · intro x y he
    have hc : (point ((germFunctor).map i) x).val ∈ i.arrow.base.toFun '' X.carrier ∩
        j.arrow.base.toFun '' Y.carrier :=
      ⟨⟨x.val,x.property,(point_map_val i x).symm⟩,
        ⟨y.val,y.property,by rw [he,point_map_val]⟩⟩
    rw [← hd] at hc
    obtain ⟨s,hs,e⟩ := hc
    let z : S.carrier := ⟨s,hs⟩
    have hw : point ((germFunctor).map i) (point ((germFunctor).map p) z) = point ((germFunctor).map i) x := by
      apply Subtype.ext
      rw [point_map_val, point_map_val p]
      exact e
    exact ⟨z,a hw,b (by rw [← point_comp,h.commutes.symm,point_comp,hw,he])⟩

theorem hasGluing_of_openJoin (p : S ⟶ X) (q : S ⟶ Y)
    (a : Spacetime.OpenJoin p.arrow.base q.arrow.base S.carrier X.carrier Y.carrier)
    (hp : Function.Injective p.arrow.base.toFun)
    (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hm : ∀ z, p.arrow.base z ∈ X.carrier → q.arrow.base z ∈ Y.carrier → z ∈ S.carrier) :
    HasGluing ((germFunctor).map p) ((germFunctor).map q) := by
  obtain ⟨z,i,j,hi,hj,po⟩ := glue_restrict p q a hp hx hy hm
  have h : GluedRegions ((germFunctor).map (trim p a.leftRestriction a.l_eq))
    ((germFunctor).map (trim q a.rightRestriction a.r_eq))
      ((germFunctor).map i) ((germFunctor).map j) := by
    refine GluedRegions.of_images _ _ _ _ po ?_ ?_ ?_ ?_
    · rw [hi]; exact a.hi
    · rw [hj]; exact a.hj
    · rw [hi,hj]; rfl
    · rw [trim_base,hi,hj]; exact meet_trim p q a hm
  have t : HasGluing ((germFunctor).map (trim p a.leftRestriction a.l_eq))
    ((germFunctor).map (trim q a.rightRestriction a.r_eq)) :=
    ⟨_,gluedSubset_compact p q a hx hy,_,_,h⟩
  refine t.of_iso (Localization.isoOfHom germFunctor (shrink sources) _ (S.incl_shrink _ a.containsSubset))
    (Localization.isoOfHom germFunctor (shrink sources) _ (X.incl_shrink _ a.left))
    (Localization.isoOfHom germFunctor (shrink sources) _ (Y.incl_shrink _ a.right)) ?_ ?_
  · simp only [Localization.isoOfHom_hom, ← Functor.map_comp, trim_incl]
  · simp only [Localization.isoOfHom_hom, ← Functor.map_comp, trim_incl]

theorem Meet.nonempty_join [LocallyCompactSpace ModelSpace] {f : germOf S ⟶ germOf X} {g : germOf S ⟶ germOf Y}
    (h : Meet f g) (hs : IsCompact S.carrier) (hx : IsCompact X.carrier)
    (hy : IsCompact Y.carrier) (hne : S.carrier.Nonempty)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g)) :
    HasGluing f g := by
  obtain ⟨D,s,hs',p,q,ep,eq,hp,hq,hm⟩ := h.embeddings hs hf hg
  obtain ⟨x,hx'⟩ := hne
  obtain ⟨z,hz,_⟩ := hs'.2 hx'
  obtain ⟨a⟩ := Spacetime.openJoin_exists p.arrow.base q.arrow.base
    (compact_of_shrink s hs' hs) hx hy ⟨z,hz⟩ hp hq p.valid q.valid hm
  refine (hasGluing_of_openJoin p q a hp hx hy hm).of_iso
    (Localization.isoOfHom germFunctor (shrink sources) s hs') (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.comp_id _).trans ep.symm
  · exact (Category.comp_id _).trans eq.symm

end Wormholes.Source.SmoothStack.GermRep
