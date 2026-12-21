module

public import Wormholes.SourceComposition
public import Wormholes.SourceTwistNaturality

/-!
# Extending the twist across a bordism (§3.2.1, (3.23)–(3.24))

Naturality on unitary isomorphisms follows from the Hermitian
structure. Here the paper requires θ_D ∘ N = N ∘ θ_B for **every**
bordism N : B ⟶ D. With all boundaries viewed as outgoing, this
means a single 𝓧-automorphism of the germ of spacetime along N must
induce the prescribed twists on all components of its boundary.

`twistsExtend_iff_naturality` proves the equivalence. There is no
choice of a preferred extension, and no assumption that arbitrary
𝓧-isomorphisms preserve prescribed Hermitian structures.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W Z : sources.GermRep}

open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R U V : Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

local notation "germOf" => Functor.obj (germs sources)

local notation "regions" => outgoingRegions sliceFunctor

variable (sliceFunctor) (hermitianData : Boundary.HermitianData Component)

/-- For each compact region with all its boundary identifications,
require a simultaneous extension of the twists of the components. -/
def BoundaryTwistsExtend : Prop :=
  ∀ {B : Boundary.{w} Component} {X : sources.GermRep} (a : BoundaryMaps sliceFunctor B X), OutgoingBoundary a →
    ∃ e : germOf X ≅ germOf X, ∀ i, a i ≫ e.hom = (sliceFunctor.map (hermitianData.twistIso.hom.app
      (B.piece i))).iso.hom ≫ a i

theorem twistsExtend_iff_invariant :
    BoundaryTwistsExtend.{u,v,h,v',u',z,k,w} sliceFunctor hermitianData ↔ ∀ {B : Boundary.{w} Component}
      (x : OutgoingIsoClass (regions).restriction B),
      relabelBoundary (Boundary.twist hermitianData.twistIso B) x = x := by
  constructor
  · intro t B x
    obtain ⟨X,a,h,k⟩ := has_outgoing x
    obtain ⟨e,he⟩ := t a k
    exact ((h.transport e).relabelBoundary (Boundary.twist hermitianData.twistIso B) a (funext fun i =>
      (he i).symm)).eq h
  · intro t B X a k
    obtain ⟨x,h⟩ := k.represents
    have h' : Displays (relabelBoundary (Boundary.twist hermitianData.twistIso B) x) a := by rw [t]; exact h
    obtain ⟨e,he⟩ := h.compare h'.pull
    exact ⟨e,fun i => congrFun he i⟩

theorem twistsExtend_iff_naturality (r : hermitianData.HermitianLaws) :
    BoundaryTwistsExtend.{u,v,h,v',u',z,k,w} sliceFunctor hermitianData ↔ ∀ {B D : Boundary.{w} Component}
      (f : XBordism sliceFunctor hermitianData B D),
      relabelIncoming hermitianData (Boundary.twist hermitianData.twistIso B) f = relabelOutgoing hermitianData
        (Boundary.twist hermitianData.twistIso D) f := by
  rw [twistsExtend_iff_invariant,relabelBoundary_twist_iff,twistExtends_iff_naturality hermitianData r.square]

end Wormholes.Source.SmoothStack.GermRep.Bordism
