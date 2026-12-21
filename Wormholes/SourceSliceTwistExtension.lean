module

public import Wormholes.SourceReflectionConjugation
public import Wormholes.SourceGermCatalogue
public import Wormholes.SourceTwistNaturality
public import Wormholes.SpatialOutgoingBoundaryIdentifications

/-!
# Extending θ from the boundary of a compact 𝓧-manifold

For the full subgroupoid considered in SourceReflectionConjugation, the
extension condition is independent of the type used to index the
finitely many components. A single 𝓧-isomorphism of germs must
extend all the twists at once. The last theorem identifies this with
naturality on all bordisms, (3.23)–(3.24).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Wormholes.Spatial Germ Outward Bordism

universe u v h v' u' w w' z k
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation} {boundaryModel :
    Set ModelSpace}

namespace Bordism

variable {Component : Type z} [Groupoid.{k} Component] {sliceFunctor : Component ⥤ Slice sources boundaryModel}

def OutgoingRegion.reindex (b : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor) {ι : Type w'} [Finite ι]
    (e : ι ≃ b.boundary.Index) : OutgoingRegion.{u,v,h,v',u',z,k,w'} sliceFunctor where
  region := b.region
  boundary := ⟨ι, b.boundary.piece ∘ e⟩
  boundaryMaps i := b.boundaryMaps (e i)
  boundaryIdentifications := {
    compact := b.boundaryIdentifications.compact
    embedded := {
      inj i := b.boundaryIdentifications.embedded.inj (e i)
      disjoint := fun _ _ h => b.boundaryIdentifications.embedded.disjoint (e.injective.ne h) }
    sides i := b.boundaryIdentifications.sides (e i)
    boundary := b.boundaryIdentifications.boundary.trans (e.surjective.iUnion_comp (fun j =>
      spatialImage (X := b.region) (S := (boundaryComponents sliceFunctor b.boundary j).germRep)
        (b.boundaryMaps j))).symm }

end Bordism

namespace Slice.Domain.Reflection

variable {D : Domain conjugation boundaryModel} (R : D.Reflection)
local notation "germOf" => Functor.obj (germs sources)
local notation "componentGerm" => D.inclusion ⋙ Slice.forget sources boundaryModel

def BoundaryTwistsExtend : Prop :=
  ∀ b : OutgoingRegion.{u,v,h,v',u',_,_,w} D.inclusion, ∃ i : germOf b.region ≅ germOf b.region,
    ∀ j, b.boundaryMaps j ≫ i.hom = R.germTwist (b.boundary.piece j) ≫ b.boundaryMaps j

theorem BoundaryTwistsExtend.resize (h : R.BoundaryTwistsExtend.{u,v,h,v',u',w}) :
    R.BoundaryTwistsExtend.{u,v,h,v',u',w'} := by
  intro b
  let _ := Fintype.ofFinite b.boundary.Index
  let e : ULift.{w} (Fin (Fintype.card b.boundary.Index)) ≃ b.boundary.Index :=
    Equiv.ulift.trans (Fintype.equivFin b.boundary.Index).symm
  obtain ⟨i,hi⟩ := h (b.reindex e)
  refine ⟨i,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := e.surjective j
  exact hi k

theorem boundaryTwistsExtend_iff :
    R.BoundaryTwistsExtend.{u,v,h,v',u',w} ↔
      TwistExtends (outgoingRegions.{u,v,h,v',u',_,_,w} D.inclusion).restriction R.data := by
  rw [(outgoingRegions D.inclusion).extends_iff R.data]
  refine forall_congr' fun b => exists_congr fun i => ?_
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  change _ ↔ b.boundaryMaps j ≫ i.hom =
    (componentGerm).map (R.data.twistIso.hom.app (b.boundary.piece j)) ≫ b.boundaryMaps j
  rw [R.map_twist]
  rfl

theorem boundaryTwistsExtend_iff_natural (h₀ : R.ConjugatesReflection) :
    R.BoundaryTwistsExtend.{u,v,h,v',u',w} ↔
    ∀ {B D' : Boundary.{w} D.AdmissibleSlice}
      (x : BordismIsoClass (outgoingRegions D.inclusion).restriction R.data B D'),
      relabelIncoming R.data (Boundary.twist R.data.twistIso B) x =
        relabelOutgoing R.data (Boundary.twist R.data.twistIso D') x :=
  R.boundaryTwistsExtend_iff.trans
    (twistExtends_iff_naturality R.data (R.conjugatesReflection_iff.mp h₀).square)

end Slice.Domain.Reflection
end Wormholes.Source.SmoothStack.GermRep
