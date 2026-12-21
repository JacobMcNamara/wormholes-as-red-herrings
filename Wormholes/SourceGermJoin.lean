module

public import Wormholes.SourceGermGluingNonempty
public import Wormholes.SourceGermEmptyJoin

/-!
# Existence and uniqueness of the glued germ of spacetime

For compact subsets, the meeting condition and injectivity on points
suffice. These hypotheses concern only the original identifications of
the common boundary. In the ordinary stack case the glued 𝓧-manifold
is unique up to a unique isomorphism fixing both maps of the pieces.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

section
variable {descentLevel : DescentLevel} {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)


/-- No connectedness or nonemptiness hypothesis on the common boundary. -/
theorem Meet.hasGluing [LocallyCompactSpace ModelSpace] {f : germOf S ⟶ germOf X} {g : germOf S ⟶ germOf Y}
    (h : Meet f g)
    (hs : IsCompact S.carrier) (hx : IsCompact X.carrier) (hy : IsCompact Y.carrier)
    (hf : Function.Injective (point f)) (hg : Function.Injective (point g)) :
    HasGluing f g := by
  rcases S.carrier.eq_empty_or_nonempty with he|hne
  · exact hasGluing_empty f g he hx hy
  · exact h.nonempty_join hs hx hy hne hf hg

end

variable {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {X Y S T : sources.GermRep}
local notation "germOf" => Functor.obj (germs sources)

theorem GluedRegions.unique_iso {f : germOf S ⟶ germOf X} {g : germOf S ⟶ germOf Y} {R : sources.GermRep}
    {i : germOf X ⟶ germOf T} {j : germOf Y ⟶ germOf T}
    {u : germOf X ⟶ germOf R} {v : germOf Y ⟶ germOf R} (h : GluedRegions f g i j) (k : GluedRegions f g u v) :
    ∃! e : germOf T ≅ germOf R, i ≫ e.hom = u ∧ j ≫ e.hom = v := by
  obtain ⟨m,hm,hn⟩ := h.gluingSquare.exists_desc u v k.gluingSquare.commutes
  obtain ⟨n,hp,hq⟩ := k.gluingSquare.exists_desc i j h.gluingSquare.commutes
  have e : m ≫ n = 𝟙 _ := by
    apply h.gluingSquare.hom_ext
    · rw [← Category.assoc,hm,hp,Category.comp_id]
    · rw [← Category.assoc,hn,hq,Category.comp_id]
  have d : n ≫ m = 𝟙 _ := by
    apply k.gluingSquare.hom_ext
    · rw [← Category.assoc,hp,hm,Category.comp_id]
    · rw [← Category.assoc,hq,hn,Category.comp_id]
  exact ⟨⟨m,n,e,d⟩,⟨hm,hn⟩,fun _ a =>
    Iso.ext (h.gluingSquare.hom_ext (a.1.trans hm.symm) (a.2.trans hn.symm))⟩

end Wormholes.Source.SmoothStack.GermRep
