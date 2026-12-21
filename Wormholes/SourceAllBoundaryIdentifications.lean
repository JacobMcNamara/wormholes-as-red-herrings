module

public import Wormholes.SourceComposition

/-!
# All boundary identifications of 𝓧-bordisms (§3.1)

For fixed boundary B, forgetting ρ_B gives a bijection of bordism
classes, `allBoundaryIdentifications`. The arrow of time is retained.
The boundary identifications still range over all the 𝓧-isomorphisms
of §3.1. Changing such an identification by a unitary isomorphism
agrees with the action on the pairs (B,ρ_B).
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


local notation "regions" => outgoingRegions sliceFunctor

/-- Bordisms from ∅ to B with the specified arrow of time on B.
No Hermitian structure is specified here. -/
abbrev OutgoingXClass (B : Boundary.{w} (Slice sources boundaryModel)) :=
  OutgoingIsoClass (outgoingRegions (𝟭 (Slice sources boundaryModel))).restriction B

abbrev forgetEdges (a : BoundaryMaps sliceFunctor B X) :
    BoundaryMaps (𝟭 (Slice sources boundaryModel)) ((Boundary.map sliceFunctor).obj B) X := a

theorem underlying_exists (x : OutgoingIsoClass (regions).restriction B) :
    ∃ y : OutgoingXClass ((Boundary.map sliceFunctor).obj B),
      ∀ {Y : sources.GermRep} (b : BoundaryMaps sliceFunctor B Y), Displays x b ↔
        Displays y (forgetEdges b) := by
  obtain ⟨X,a,hx,h⟩ := has_outgoing x
  have t : OutgoingBoundary (forgetEdges a) := ⟨h.compact,⟨h.embedded.inj,h.embedded.disjoint⟩,
    h.sides,h.boundary⟩
  obtain ⟨y,hy⟩ := t.represents
  refine ⟨y,fun {Y} b => ⟨fun hb => ?_,fun hb => ?_⟩⟩
  · obtain ⟨e,he⟩ := hx.compare hb
    have k : along a e.hom = b := he
    rw [← k]
    exact hy.transport e
  · obtain ⟨e,he⟩ := hy.compare hb
    have k : along a e.hom = b := he
    rw [← k]
    exact hx.transport e

def forgetClass (x : OutgoingIsoClass (regions).restriction B) : OutgoingXClass ((Boundary.map
    sliceFunctor).obj B) :=
  (underlying_exists x).choose

theorem displays_iff_underlying {x : OutgoingIsoClass (regions).restriction B}
    {a : BoundaryMaps sliceFunctor B X} :
    Displays x a ↔ Displays (forgetClass x) (forgetEdges a) :=
  (underlying_exists x).choose_spec a

theorem forgetClass_bijective (sliceFunctor : Component ⥤ Slice sources boundaryModel)
    (B : Boundary.{w} Component) :
    Function.Bijective (forgetClass (sliceFunctor := sliceFunctor) (B := B)) := by
  constructor
  · intro x y e
    obtain ⟨X,a,hx,-⟩ := has_outgoing x
    have k := (displays_iff_underlying (a := a)).mp hx
    rw [e] at k
    exact hx.eq ((displays_iff_underlying (a := a)).mpr k)
  · intro y
    obtain ⟨X,b,hy,h⟩ := has_outgoing y
    let a : BoundaryMaps sliceFunctor B X := b
    have t : OutgoingBoundary a := ⟨h.compact,⟨h.embedded.inj,h.embedded.disjoint⟩,h.sides,h.boundary⟩
    obtain ⟨x,hx⟩ := t.represents
    exact ⟨x,((displays_iff_underlying (a := a)).mp hx).eq hy⟩

/-- Forgetting the extra structure at a fixed boundary gives
a bijection on all 𝓧-isomorphism classes of bordisms relative
to the boundary. -/
def allBoundaryIdentifications (sliceFunctor : Component ⥤ Slice sources boundaryModel)
    (B : Boundary.{w} Component) :
    OutgoingIsoClass (outgoingRegions sliceFunctor).restriction B ≃ OutgoingXClass ((Boundary.map
      sliceFunctor).obj B) :=
  Equiv.ofBijective (forgetClass (sliceFunctor := sliceFunctor) (B := B)) (forgetClass_bijective sliceFunctor B)

/-- Change boundary identifications by any 𝓧-isomorphism u. -/
def changeBoundaryByXIso (u : (Boundary.map sliceFunctor).obj B ⟶ (Boundary.map sliceFunctor).obj D) :
    OutgoingIsoClass (regions).restriction B ≃ OutgoingIsoClass (regions).restriction D :=
  (allBoundaryIdentifications sliceFunctor B).trans ((relabelBoundary u).trans (allBoundaryIdentifications
    sliceFunctor D).symm)

theorem changeBoundaryByXIso_unitary (u : B ⟶ D) (x : OutgoingIsoClass (regions).restriction B) :
    changeBoundaryByXIso (sliceFunctor := sliceFunctor) ((Boundary.map sliceFunctor).map u) x =
      relabelBoundary u x := by
  obtain ⟨X,a,hx,-⟩ := has_outgoing (relabelBoundary u x)
  have h : Displays (relabelBoundary u x) a := hx
  apply (allBoundaryIdentifications sliceFunctor D).injective
  unfold changeBoundaryByXIso
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  have k := displays_iff_underlying.mp h.pull
  exact (k.relabelBoundary ((Boundary.map sliceFunctor).map u) (forgetEdges a) rfl).eq
    (displays_iff_underlying.mp h)

end Wormholes.Source.SmoothStack.GermRep.Bordism
