module

public import Wormholes.GermSpacetimeSelfGluing
public import Wormholes.GermSpacetimeInitial
public import Wormholes.SpatialSupertrace

/-!
# The super-trace of a bordism A → A

Identify each incoming component with the corresponding outgoing
component, as in (3.27). The simultaneous coequalizer of the pairs
of boundary maps has empty boundary and gives a bordism ∅ → ∅.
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

variable {x y : ComponentMaps Φ A U}
  (q : FamilySum (fun i => Φ.obj (A.piece i)))

def FamilySum.boundaryCoequalizer (p : ClosedCoequalizer (q.desc x) (q.desc y)) : BoundaryCoequalizer x y where
  apex := p.apex
  map := p.map
  match_ends := by
    funext i
    change x i ≫ p.map = y i ≫ p.map
    rw [← q.leg_desc x i,← q.leg_desc y i,Category.assoc,Category.assoc,p.match_ends]
  universal := by
    intro T z hz
    apply p.universal
    apply q.ext
    intro i
    rw [← Category.assoc,← Category.assoc,q.leg_desc,q.leg_desc]
    exact congrFun hz i

theorem IdentifiesBoundary.close [LocallyCompactSpace ModelSpace] (h : IdentifiesBoundary boundaryModel σ x y) :
    ∃ p : BoundaryCoequalizer x y, frontier p.apex.region.carrier = ∅ := by
  let u := familySum (fun i => Φ.obj (A.piece i))
  have ha : Region.image (u.desc x).val = componentImages x := u.image_desc x
  have hb : Region.image (u.desc y).val = componentImages y := u.image_desc y
  obtain ⟨p⟩ := exists_closedCoequalizer (u.desc x) (u.desc y) (u.desc_injective h.incomingEmbedded)
    (u.desc_injective h.outgoingEmbedded) (by rw [ha,hb]; exact h.separate)
    (by rw [ha,hb]; exact h.boundary) (u.facing fun i => (h.facing h i).symm)
  exact ⟨u.boundaryCoequalizer p,p.closed⟩

variable (o : RespectsArrowOfTime forgetArrow σ)

include o in
theorem closed_under_supertrace [LocallyCompactSpace ModelSpace] (boundaryModel : Set ModelSpace) :
    (outgoingRegions.{u,v,h,w,z} boundaryModel σ).realization.ClosedUnderSupertrace forgetArrow := by
  intro A f
  obtain ⟨U,x,y,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨p,hp⟩ := h.close
  exact ⟨closedBordism o boundaryModel p.apex hp,U,x,y,p,hf,closedBordism_rep o boundaryModel p.apex hp⟩

end Wormholes.Spatial.Germ.Spacetime
