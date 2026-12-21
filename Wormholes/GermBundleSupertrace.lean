module

public import Wormholes.GermBundleSelfGluing
public import Wormholes.GermBundleClosedBordisms
public import Wormholes.GermBundleFamily
public import Wormholes.SpatialSupertrace

/-!
# The super-trace for discrete principal bundles

For each component of A, identify the incoming and outgoing copies
in a bordism A → A using the prescribed maps of bundles. This
implements (3.27), including for disconnected A and A = ∅.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open Outward Outward.ComponentMaps Spacetime
universe z t
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle action G}
  {A B C : Boundary.{z} N} {U V W : RegionWithBundle action G}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).base.region.carrier}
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
    ∃ p : BoundaryCoequalizer x y, frontier p.apex.base.region.carrier = ∅ := by
  unfold IdentifiesBoundary at h
  let u := familySum (fun i => Φ.obj (A.piece i))
  have ha : Region.image (u.desc x).down.val = componentImages (downValues Φ x) := by
    rw [u.desc_down]
    exact u.base.image_desc _
  have hb : Region.image (u.desc y).down.val = componentImages (downValues Φ y) := by
    rw [u.desc_down]
    exact u.base.image_desc _
  have hi : Function.Injective (Region.point (u.desc x).down.val) := by
    rw [u.desc_down]
    exact u.base.desc_injective h.incomingEmbedded
  have hj : Function.Injective (Region.point (u.desc y).down.val) := by
    rw [u.desc_down]
    exact u.base.desc_injective h.outgoingEmbedded
  have hh : Region.Facing (u.desc x).down.val (u.desc y).down.val := by
    rw [u.desc_down,u.desc_down]
    exact u.base.facing fun i => (h.facing h i).symm
  obtain ⟨p⟩ := exists_closedCoequalizer (u.desc x) (u.desc y) hi hj
    (by rw [ha,hb]; exact h.separate) (by rw [ha,hb]; exact h.boundary) hh
  exact ⟨u.boundaryCoequalizer p,p.closed⟩

variable (o : Spacetime.RespectsArrowOfTime (baseInterface forgetArrow) σ)

include o in
theorem closed_under_supertrace [LocallyCompactSpace ModelSpace] (boundaryModel : Set ModelSpace) :
    (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).realization.ClosedUnderSupertrace forgetArrow := by
  intro A f
  obtain ⟨U,x,y,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨p,hp⟩ := h.close
  exact ⟨closedBordism o boundaryModel p.apex hp,U,x,y,p,hf,closedBordism_rep o boundaryModel p.apex hp⟩

end Wormholes.Spatial.Germ.RegionWithBundle
