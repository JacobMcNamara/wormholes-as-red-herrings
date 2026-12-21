module

public import Wormholes.SourceGermOperations
public import Wormholes.SourceGermFullSum
public import Wormholes.SpatialGluingEmpty

/-!
# Closed bordisms are the 𝓧-isomorphism classes of closed 𝓧-manifolds

A compact region with empty frontier is open in the ambient spacetime.
Restricting to it gives a closed 𝓧-manifold. Conversely, take the germ
along an entire closed 𝓧-manifold. Full faithfulness of `fullGerm`
identifies the isomorphisms of these germs with the 𝓧-isomorphisms
of the closed manifolds.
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

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

variable (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

def ofPresentation (m : sources.ClosedXManifold) : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component) :=
  (closed_boundary o _ (fullGerm_compact m) isOpen_univ).choose

theorem ofPresentation_boundary (m : sources.ClosedXManifold) :
    (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow
      ((ofPresentation.{u,v,h,v',u',z,k,w} o) m)
      (nil (componentGerm) ((fullGerm sources).obj (sources.underlying m)))
      (nil (componentGerm) ((fullGerm sources).obj (sources.underlying m))) :=
  (closed_boundary o _ (fullGerm_compact m) isOpen_univ).choose_spec

theorem ofPresentation_eq (m n : sources.ClosedXManifold) :
    (ofPresentation.{u,v,h,v',u',z,k,w} o) m = (ofPresentation.{u,v,h,v',u',z,k,w} o) n ↔
      sources.classOf m.1 m.2 = sources.classOf n.1 n.2 := by
  rw [classOf_eq_iff_germ]
  constructor
  · intro he
    have h := ofPresentation_boundary.{u,v,h,v',u',z,k,w} o m
    rw [he] at h
    obtain ⟨e,_⟩ := h.compare (ofPresentation_boundary o n)
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact (ofPresentation_boundary o m).iso (ofPresentation_boundary o n) e (post_nil _) (post_nil _)

def ofClass : sources.ClosedIsoClass → BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w}
    sliceFunctor).restriction hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component) :=
  Quotient.lift (s := sources.related) (ofPresentation.{u,v,h,v',u',z,k,w} o) (by
    intro m n h
    exact (ofPresentation_eq o m n).mpr (Quotient.sound h))

theorem ofClass_bijective :
    Function.Bijective (ofClass.{u,v,h,v',u',z,k,w} o) := by
  constructor
  · intro x y h
    obtain ⟨m,rfl⟩ := sources.exists_presentation x
    obtain ⟨n,rfl⟩ := sources.exists_presentation y
    exact (ofPresentation_eq.{u,v,h,v',u',z,k,w} o m n).mp h
  · intro f
    obtain ⟨X,hf,hc,ho⟩ := closed_representative o f
    obtain ⟨m,⟨e⟩⟩ := closed_presentation hc ho
    exact ⟨sources.classOf m.1 m.2,(hf.iso (ofPresentation_boundary o m) e
      (post_nil _) (post_nil _)).symm⟩

def identify : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData
    (Boundary.empty.{w} Component) (Boundary.empty.{w} Component) ≃ sources.ClosedIsoClass :=
  (Equiv.ofBijective _ (ofClass_bijective o)).symm

theorem identify_presentation (m : sources.ClosedXManifold) :
    (identify.{u,v,h,v',u',z,k,w} o) ((ofPresentation.{u,v,h,v',u',z,k,w} o) m) = sources.classOf m.1 m.2 :=
  (identify.{u,v,h,v',u',z,k,w} o).apply_symm_apply (sources.classOf m.1 m.2)

theorem identify_eq {f : BordismIsoClass (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction
    hermitianData (Boundary.empty.{w} Component) (Boundary.empty.{w} Component)} {m : sources.ClosedXManifold}
    (h : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.Represents forgetArrow f
      (nil (componentGerm) ((fullGerm sources).obj (sources.underlying m)))
      (nil (componentGerm) ((fullGerm sources).obj (sources.underlying m)))) :
    (identify.{u,v,h,v',u',z,k,w} o) f = sources.classOf m.1 m.2 := by
  rw [h.eq (ofPresentation_boundary o m),identify_presentation]

theorem identify_initial : (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).realization.InitialEmpty
    forgetArrow ((identify.{u,v,h,v',u',z,k,w} o).symm 1) := by
  let ini := fullGerm_initial sources
  exact ⟨_,ofPresentation_boundary o sources.emptyPresentation,
    fun T => ⟨⟨ini.to T⟩,⟨ini.hom_ext⟩⟩⟩

end Bordism

end Wormholes.Source.SmoothStack.GermRep
