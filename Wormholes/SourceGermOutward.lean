module

public import Wormholes.SourceBoundaryPair

/-!
# Presenting a bordism A ⟶ B with all boundaries outgoing

Reverse the arrow of time on A to obtain B ⊔ A^∨, as in (3.10).
The future side at A^∨ is the past side at A. Reversing the arrow
of time preserves the underlying germ of spacetime, so the boundary
images and their embeddedness are unchanged.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Set Wormholes.Spatial Wormholes.Spatial.Germ Outward

universe u v h v' u' z k w
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {X : sources.GermRep}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B D : Boundary.{w} Component} {hermitianData : Boundary.HermitianData Component}

local notation "germOf" => Functor.obj (germs sources)
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

def Reverses (forgetArrow : ForgetArrowOfTime hermitianData (componentGerm)) : Prop :=
  ∀ i : Component, CarriesSide (S := (sliceFunctor.obj (hermitianData.reverseArrowOfTime.obj i)).germRep) (X :=
    (sliceFunctor.obj i).germRep)
    (forgetArrow.underlyingIso.hom.app i) (sliceFunctor.obj (hermitianData.reverseArrowOfTime.obj
      i)).sides.future (sliceFunctor.obj i).sides.past

variable (forgetArrow : ForgetArrowOfTime hermitianData (sliceFunctor ⋙ Slice.forget sources boundaryModel))

theorem spatialImage_incoming (a : BoundaryMaps sliceFunctor B X) (i : B.Index) :
    spatialImage (S := (boundaryComponents sliceFunctor (hermitianData.dual B) i).germRep) (X := X)
      (forgetArrow.incoming (A := B) a i) =
      spatialImage (S := (boundaryComponents sliceFunctor B i).germRep) (X := X) (a i) :=
  spatialImage_pre_iso (S := (boundaryComponents sliceFunctor (hermitianData.dual B) i).germRep) (X :=
    (boundaryComponents sliceFunctor B i).germRep)
    (Y := X) (forgetArrow.underlyingIso.app (B.piece i)) (a i)

theorem boundaryImage_incoming (a : BoundaryMaps sliceFunctor B X) :
    boundaryImage (sliceFunctor := sliceFunctor) (B := hermitianData.dual B) (X := X)
      (forgetArrow.incoming (A := B) a) = boundaryImage a :=
  iUnion_congr (spatialImage_incoming forgetArrow a)

private theorem inj_pre_iff {S T : sources.GermRep} (e : germOf S ≅ germOf T) (a : germOf T ⟶ germOf X) :
    Function.Injective (point (e.hom ≫ a)) ↔ Function.Injective (point a) := by
  constructor
  · intro h x y hxy
    obtain ⟨p,rfl⟩ := (homeomorph e).surjective x
    obtain ⟨q,rfl⟩ := (homeomorph e).surjective y
    exact congrArg (homeomorph e) (h (by rw [point_comp,point_comp]; exact hxy))
  · intro h x y he
    rw [point_comp,point_comp] at he
    exact (homeomorph e).injective (h he)

theorem embedded_incoming_iff (a : BoundaryMaps sliceFunctor B X) :
    Embedded (sliceFunctor := sliceFunctor) (B := hermitianData.dual B) (X := X) (forgetArrow.incoming (A :=
      B) a) ↔ Embedded a := by
  have hi (i : B.Index) := inj_pre_iff (S := (boundaryComponents sliceFunctor (hermitianData.dual B) i).germRep)
    (T := (boundaryComponents sliceFunctor B i).germRep) (X := X) (forgetArrow.underlyingIso.app (B.piece i))
      (a i)
  constructor
  · intro h
    refine ⟨fun i => (hi i).mp (h.inj i),?_⟩
    intro i j hij
    rw [← spatialImage_incoming forgetArrow a i, ← spatialImage_incoming forgetArrow a j]
    exact h.disjoint hij
  · intro h
    refine ⟨fun i => (hi i).mpr (h.inj i),?_⟩
    intro i j hij
    rw [spatialImage_incoming forgetArrow a i, spatialImage_incoming forgetArrow a j]
    exact h.disjoint hij

variable {forgetArrow}

theorem outgoing_iff (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X} :
    OutgoingBoundary (sliceFunctor := sliceFunctor) (B := D.sum (hermitianData.dual B)) (X := X)
      (ComponentMaps.join (componentGerm) b (forgetArrow.incoming (A := B) a)) ↔
        BoundaryIdentifications a b := by
  have hfoot := boundaryImage_join (D := hermitianData.dual B) b (forgetArrow.incoming (A := B) a)
  have hemb := embedded_join (D := hermitianData.dual B) b (forgetArrow.incoming (A := B) a)
  rw [boundaryImage_incoming forgetArrow a, union_comm] at hfoot
  rw [embedded_incoming_iff forgetArrow a, boundaryImage_incoming forgetArrow a] at hemb
  constructor
  · intro h
    have he := hemb.mp h.embedded
    refine ⟨h.compact, he.2.1, he.1, ?_, fun j => h.sides (.inl j), he.2.2.symm,
      h.boundary.trans hfoot⟩
    · intro i
      let v : germOf (boundaryComponents sliceFunctor (hermitianData.dual B) i).germRep ≅ germOf
        (boundaryComponents sliceFunctor B i).germRep :=
        forgetArrow.underlyingIso.app (B.piece i)
      have hs : OmitsSide (X := X) (S := (boundaryComponents sliceFunctor (hermitianData.dual B) i).germRep)
          (v.hom ≫ a i) (boundaryComponents sliceFunctor (hermitianData.dual B) i).sides.future :=
            h.sides (.inr i)
      have hp := hs.pre (CarriesSide.symm (i := v) (o (B.piece i)))
      rwa [v.inv_hom_id_assoc] at hp
  · intro h
    refine ⟨h.compact, hemb.mpr ⟨h.outgoingEmbedded,h.incomingEmbedded,h.separate.symm⟩, ?_,
      h.boundary.trans hfoot.symm⟩
    rintro (i | i)
    · exact h.outgoing i
    · exact (h.incoming i).pre (o (B.piece i))

end Wormholes.Source.SmoothStack.GermRep.Bordism
