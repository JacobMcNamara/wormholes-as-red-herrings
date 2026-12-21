module

public import Wormholes.GermSpacetimeOutgoingRegions
public import Wormholes.GermRegionSideChange
public import Wormholes.GermSpacetimeRelabel
public import Wormholes.GermSpacetimeSplit

/-!
# The outward arrow of time on the boundary of a bordism

Morphisms of the spatial groupoid preserve the arrow of time. On
forgetting that arrow, the identification for X^∨ exchanges future
and past. These properties let us express the boundary of a bordism
A → B as a single outgoing boundary with B and A^∨ as summands.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open StructuredRegion Outward Outward.ComponentMaps
universe z
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {A B C : Boundary.{z} N} {U V W : StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}


/-- The maps preserve the specified sides and reversal of the
arrow of time exchanges them. The condition concerns coorientation
along the slice. No orientation of spacetime is required here. -/
structure RespectsArrowOfTime (forgetArrow : ForgetArrowOfTime hermitianData Φ) (σ : ∀ i : N,
    Sides (Φ.obj i).region.carrier) : Prop where
  natural : ∀ {i j : N} (f : i ⟶ j), Region.SideChange (Φ.map f).val (σ i).futureᶜ (σ j).futureᶜ
  reverse : ∀ i : N, Region.SideChange (forgetArrow.underlyingIso.hom.app i).val
    (σ (hermitianData.reverseArrowOfTime.obj i)).futureᶜ (σ i).pastᶜ

variable (o : RespectsArrowOfTime forgetArrow σ)

include o in
theorem Outgoing.relabel (h : Outgoing boundaryModel σ b) (u : A ⟶ B) :
    Outgoing boundaryModel σ (pull Φ u b) where
  regular := h.regular
  embedded := h.embedded.pull u
  sides i := (o.natural (u.onPiece i).hom).pulls (h.sides (u.indexEquiv i))
  boundary := h.boundary.trans (componentImages_pull u b).symm

include o in
theorem outgoing_iff : Outgoing boundaryModel σ (Outward.ComponentMaps.join Φ b (forgetArrow.incoming a)) ↔
    IdentifiesBoundary boundaryModel σ a b := by
  constructor
  · intro h
    have he := (embedded_join b (forgetArrow.incoming a)).mp h.embedded
    rw [embedded_incoming_iff, componentImages_incoming] at he
    refine ⟨h.regular,he.2.1,he.1,?_,fun j => h.sides (.inl j),he.2.2.symm,?_⟩
    · intro i
      let k := (StructuredRegion.forget action).mapIso (forgetArrow.underlyingIso.app (A.piece i))
      have hi := Region.SideChange.inv k (o.reverse (A.piece i))
      have hx : Region.Pulls ((forgetArrow.outgoing (A := A) (forgetArrow.incoming a)) i).val
          (σ (A.piece i)).pastᶜ :=
        hi.pulls (h.sides (.inr i))
      rwa [forgetArrow.out_in] at hx
    · rw [h.boundary,componentImages_join,componentImages_incoming,union_comm]
  · intro h
    refine ⟨h.regular,?_,?_,?_⟩
    · rw [embedded_join, embedded_incoming_iff, componentImages_incoming]
      exact ⟨h.outgoingEmbedded,h.incomingEmbedded,h.separate.symm⟩
    · rintro (i | i)
      · exact h.outgoing i
      · exact (o.reverse (A.piece i)).pulls (h.incoming i)
    · rw [h.boundary,componentImages_join,componentImages_incoming,union_comm]

end Wormholes.Spatial.Germ.Spacetime
