module

public import Wormholes.SourceEnrichedQuotient
public import Wormholes.SourceEnrichedSums
public import Wormholes.SourceHigherBoundaryIdentifications

/-!
# Equality of bordisms up to homotopy of the boundary identifications

On a common neighborhood fix the underlying local diffeomorphism
and allow a homotopy of the identification of 𝓧-structures. We give
the resulting criteria for equality of bordism classes and for the
twist on the boundary to extend.
-/

@[expose] public section

namespace Wormholes.Source.SmoothPresentation

open CategoryTheory Wormholes.Spatial Germ Outward Outward.ComponentMaps
open SmoothStack.GermRep SmoothStack.GermRep.Bordism

universe u v h v' u' z k w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  (A : SmoothPresentation.{u,v,h,v',u'} smoothModel)
  {X Y Z : A.stack.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace}
    {L : Component ⥤ Slice A.stack boundaryModel}
  {B D : Boundary.{w} Component} {a : BoundaryMaps L B X} {c : BoundaryMaps L B Y}

local notation "germOf" => Functor.obj (germs A.stack)
local notation "componentGerm" => L ⋙ Slice.forget A.stack boundaryModel

private theorem square_iff (a : germOf Z ⟶ germOf X) (c : germOf Z ⟶ germOf Y) (e : germOf X ≅ germOf Y) :
    A.project.map a ≫ (A.project.mapIso e).hom = A.project.map c ↔
      Homotopic A.liftSpaces (a ≫ e.hom) c := by
  rw [← A.map_eq_iff_homotopic,Functor.map_comp]
  rfl

theorem outward_eq_iff {f g : OutgoingIsoClass (outgoingRegions L).restriction B}
    (hf : (outgoingRegions L).realization.RepresentsOutgoing f (M := germOf X) a)
    (hg : (outgoingRegions L).realization.RepresentsOutgoing g (M := germOf Y) c) :
    f = g ↔ ∃ e : A.project.obj (germOf X) ≅ A.project.obj (germOf Y),
      ∀ i, A.project.map (a i) ≫ e.hom = A.project.map (c i) := by
  rw [eq_iff_homotopic_outward A.separated hf hg]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨A.project.mapIso e,fun i => (A.square_iff _ _ e).mpr (h i)⟩
  · rintro ⟨e,h⟩
    obtain ⟨k,rfl⟩ := A.lift_iso e
    exact ⟨k,fun i => (A.square_iff _ _ k).mp (h i)⟩

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (L ⋙ Slice.forget A.stack boundaryModel)}
  {b : BoundaryMaps L D X} {d : BoundaryMaps L D Y}

/-- Equality of the original bordisms is detected by the
isomorphisms and commuting squares of the homotopy category. -/
theorem bordism_eq_iff (o : Reverses (sliceFunctor := L) forgetArrow)
    {f g : BordismIsoClass (outgoingRegions L).restriction hermitianData B D}
    (hf : (outgoingRegions L).realization.Represents forgetArrow f (M := germOf X) a b)
    (hg : (outgoingRegions L).realization.Represents forgetArrow g (M := germOf Y) c d) :
    f = g ↔ ∃ e : A.project.obj (germOf X) ≅ A.project.obj (germOf Y),
      (∀ i, A.project.map (a i) ≫ e.hom = A.project.map (c i)) ∧
      (∀ j, A.project.map (b j) ≫ e.hom = A.project.map (d j)) := by
  rw [eq_iff_homotopic A.separated o hf hg]
  constructor
  · rintro ⟨e,h,k⟩
    exact ⟨A.project.mapIso e,fun i => (A.square_iff _ _ e).mpr (h i),
      fun j => (A.square_iff _ _ e).mpr (k j)⟩
  · rintro ⟨e,h,k⟩
    obtain ⟨l,rfl⟩ := A.lift_iso e
    exact ⟨l,fun i => (A.square_iff _ _ l).mp (h i),fun j => (A.square_iff _ _ l).mp (k j)⟩

/-- Extension of the boundary twist over every region can likewise be
checked in the homotopy category. -/
theorem extends_iff (hermitianData : Boundary.HermitianData Component) :
    TwistExtends (outgoingRegions.{u,v,h,v',u',z,k,w} L).restriction hermitianData ↔
      ∀ i : OutgoingRegion.{u,v,h,v',u',z,k,w} L,
        ∃ e : A.project.obj (germOf i.region) ≅ A.project.obj (germOf i.region),
          ∀ j, A.project.map (i.boundaryMaps j) ≫ e.hom =
            A.project.map ((componentGerm).map (hermitianData.twistIso.hom.app (i.boundary.piece j))) ≫
              A.project.map (i.boundaryMaps j) := by
  rw [extends_iff_homotopic A.separated hermitianData]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨e,h⟩
    refine ⟨A.project.mapIso e,fun j => ?_⟩
    erw [← A.project.map_comp]
    exact (A.square_iff _ _ e).mpr (h j)
  · rintro ⟨e,h⟩
    obtain ⟨l,rfl⟩ := A.lift_iso e
    refine ⟨l,fun j => ?_⟩
    have k := h j
    erw [← A.project.map_comp] at k
    exact (A.square_iff _ _ l).mp k

end Wormholes.Source.SmoothPresentation
