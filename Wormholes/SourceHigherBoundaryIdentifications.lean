module

public import Wormholes.SourceHigherFamily
public import Wormholes.SourceGermFamily
public import Wormholes.SourceGermBoundaryMapsIso

/-!
# Equality of bordisms and higher identifications of 𝓧-structures

When spaces of identifications have fibrant restrictions and satisfy
separation on disjoint sums, an 𝓧-isomorphism intertwining every boundary identification
up to homotopy suffices for equality of bordisms. One can correct
the isomorphism on the target by a single automorphism homotopic to the
identity, including when both boundaries are disconnected.

These statements compare two tests on the same presentation. They do not
assume that taking the fundamental groupoid of a higher sheaf yields a stack.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Germ Outward Outward.ComponentMaps

universe u v h v' u' z k w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {lifts : sources.LiftSpaces} {X Y : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component} {a : BoundaryMaps sliceFunctor B X} {c : BoundaryMaps sliceFunctor B Y}

local notation "germOf" => Functor.obj (germs sources)
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

/-- Correct a comparison of regions simultaneously at every component with a prescribed boundary identification. -/
theorem Embedded.correct (ha : Embedded a) (hs : SeparatedOnSums lifts)
    (e : germOf X ≅ germOf Y) (h : ∀ i, Homotopic lifts (a i ≫ e.hom) (c i)) :
    ∃ u : germOf Y ≅ germOf Y, Homotopic lifts u.hom (𝟙 _) ∧ ComponentMaps.post (componentGerm) a
      (e ≪≫ u).hom = c := by
  have he := ha.post (l := e.hom) (homeomorph e).injective
  obtain ⟨u,hu,k⟩ := ((family (boundaryComponents sliceFunctor B)).homotopic_iff_target_iso
    (f := ComponentMaps.post (componentGerm) a e.hom) (g := c) hs he.inj he.disjoint).mp h
  refine ⟨u,hu,?_⟩
  change ComponentMaps.post (componentGerm) a (e.hom ≫ u.hom) = c
  erw [post_comp]
  exact funext k

theorem eq_iff_homotopic_outward (hs : SeparatedOnSums lifts)
    {f g : OutgoingIsoClass (outgoingRegions sliceFunctor).restriction B}
    (hf : (outgoingRegions sliceFunctor).realization.RepresentsOutgoing f (M := germOf X) a)
    (hg : (outgoingRegions sliceFunctor).realization.RepresentsOutgoing g (M := germOf Y) c) :
    f = g ↔ ∃ e : germOf X ≅ germOf Y, ∀ i, Homotopic lifts (a i ≫ e.hom) (c i) := by
  constructor
  · rintro rfl
    obtain ⟨e,he⟩ := hf.compare hg
    refine ⟨e,fun i => ?_⟩
    change Homotopic lifts (ComponentMaps.post (componentGerm) a e.hom i) (c i)
    rw [he]
  · rintro ⟨e,h⟩
    obtain ⟨u,_,hu⟩ := (outgoing_of_representsOutgoing hf).embedded.correct hs e h
    have k := hf.transport (e ≪≫ u)
    rw [hu] at k
    exact k.eq hg

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  {b : BoundaryMaps sliceFunctor D X} {d : BoundaryMaps sliceFunctor D Y}

/-- Equality of bordisms can be tested up to independent homotopies on
each incoming and outgoing component, keeping the comparison of regions. -/
theorem eq_iff_homotopic (hs : SeparatedOnSums lifts) (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    {f g : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData B D}
    (hf : (outgoingRegions sliceFunctor).realization.Represents forgetArrow f (M := germOf X) a b)
    (hg : (outgoingRegions sliceFunctor).realization.Represents forgetArrow g (M := germOf Y) c d) :
    f = g ↔ ∃ e : germOf X ≅ germOf Y, (∀ i, Homotopic lifts (a i ≫ e.hom) (c i)) ∧
      ∀ j, Homotopic lifts (b j ≫ e.hom) (d j) := by
  rw [eq_iff hf hg]
  constructor
  · rintro ⟨e,h₁,h₂⟩
    refine ⟨e,fun i => ?_,fun j => ?_⟩
    · change Homotopic lifts (ComponentMaps.post (componentGerm) a e.hom i) (c i)
      rw [h₁]
    · change Homotopic lifts (ComponentMaps.post (componentGerm) b e.hom j) (d j)
      rw [h₂]
  · rintro ⟨e,h₁,h₂⟩
    have h := boundaryIdentifications_of_represents o hf
    have he := (embedded_join a b).mpr ⟨h.incomingEmbedded,h.outgoingEmbedded,h.separate⟩
    obtain ⟨u,_,hu⟩ := he.correct (c := join (componentGerm) c d) hs e (by
      rintro (i | j)
      · exact h₁ i
      · exact h₂ j)
    erw [post_join,join_eq] at hu
    exact ⟨e ≪≫ u,hu⟩

/-- The full boundary twist extends exactly when it extends up to a
homotopy of the identification of the 𝓧-structure on each component. No choice of
extensions natural in the interiors is needed. -/
theorem extends_iff_homotopic (hs : SeparatedOnSums lifts) (hermitianData : Boundary.HermitianData Component) :
    TwistExtends (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData ↔
      ∀ i : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor, ∃ e : germOf i.region ≅ germOf i.region,
        ∀ j, Homotopic lifts (i.boundaryMaps j ≫ e.hom)
          ((componentGerm).map (hermitianData.twistIso.hom.app (i.boundary.piece j)) ≫ i.boundaryMaps j) := by
  rw [(outgoingRegions sliceFunctor).extends_iff hermitianData]
  constructor
  · intro h i
    obtain ⟨e,he⟩ := h i
    refine ⟨e,fun j => ?_⟩
    have h' : i.boundaryMaps j ≫ e.hom =
        (componentGerm).map (hermitianData.twistIso.hom.app (i.boundary.piece j)) ≫ i.boundaryMaps j :=
          congrFun he j
    erw [h']
    exact .refl _
  · intro h i
    obtain ⟨e,he⟩ := h i
    obtain ⟨u,_,hu⟩ := i.boundaryIdentifications.embedded.correct
      (c := ComponentMaps.pull (componentGerm) (Boundary.twist hermitianData.twistIso i.boundary)
        i.boundaryMaps) hs e he
    exact ⟨e ≪≫ u,hu⟩

end Wormholes.Source.SmoothStack.GermRep.Bordism
