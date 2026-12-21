module

public import Mathlib.CategoryTheory.Whiskering
public import Wormholes.GermBundleRegion
public import Wormholes.GermSpacetimeInitial

/-!
# Bordisms with a discrete principal bundle

The boundary maps respect the principal bundle. After forgetting
the bundle they must identify the incoming and outgoing boundaries
of the underlying region with 𝓧-structure as in §3.1.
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

def baseInterface (forgetArrow : ForgetArrowOfTime hermitianData Φ) : ForgetArrowOfTime hermitianData
    (Φ ⋙ forget action G) where
  underlyingIso := Functor.isoWhiskerRight forgetArrow.underlyingIso (forget action G)
  twice X := congrArg (fun f => (forget action G).map f) (forgetArrow.twice X)

def downValues (Φ : N ⥤ RegionWithBundle action G) (a : ComponentMaps Φ A U) :
    ComponentMaps (Φ ⋙ forget action G) A U.base := fun i => (a i).down

def IdentifiesBoundary (boundaryModel : Set ModelSpace) (σ : ∀ i : N, Sides (Φ.obj i).base.region.carrier)
    (a : ComponentMaps Φ A U) (b : ComponentMaps Φ B U) : Prop :=
  Spacetime.IdentifiesBoundary boundaryModel σ (downValues Φ a) (downValues Φ b)

structure OutgoingRegion (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).base.region.carrier) where
  region : RegionWithBundle action G
  boundary : Boundary.{z} N
  boundaryMaps : ComponentMaps Φ boundary region
  boundaryIdentifications : Spacetime.Outgoing boundaryModel σ (downValues Φ boundaryMaps)

def outgoingRegions (boundaryModel : Set ModelSpace) (σ : ∀ i : N, Sides (Φ.obj i).base.region.carrier) :
    OutgoingRegions.{z} Φ (OutgoingRegion.{u,v,h,w,z,t} boundaryModel σ) where
  region := OutgoingRegion.region
  boundary := OutgoingRegion.boundary
  boundaryMaps := OutgoingRegion.boundaryMaps

theorem down_join (a : ComponentMaps Φ A U) (b : ComponentMaps Φ B U) :
    downValues Φ (ComponentMaps.join Φ a b) =
      ComponentMaps.join (Φ ⋙ forget action G) (downValues Φ a) (downValues Φ b) := by
  funext i
  cases i <;> rfl

variable (o : Spacetime.RespectsArrowOfTime (baseInterface forgetArrow) σ)

include o in
theorem outgoing_iff :
    Spacetime.Outgoing boundaryModel σ (downValues Φ (ComponentMaps.join Φ b (forgetArrow.incoming a))) ↔
      IdentifiesBoundary boundaryModel σ a b := by
  rw [down_join]
  exact Spacetime.outgoing_iff o

include o in
theorem represents_of_identifiesBoundary (h : IdentifiesBoundary boundaryModel σ a b) :
    ∃ f : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData A B,
      (outgoingRegions boundaryModel σ).realization.Represents forgetArrow f a b := by
  let P := outgoingRegions.{u,v,h,w,z,t} boundaryModel σ
  let x : OutgoingRegion.{u,v,h,w,z,t} boundaryModel σ :=
    ⟨U,_,ComponentMaps.join Φ b (forgetArrow.incoming a),(outgoing_iff o).mpr h⟩
  refine ⟨present (R := P.restriction) (P.item x) (𝟙 _),?_⟩
  have he := P.realization.representsOutgoing_present (P.item x) (𝟙 _)
  rw [pull_id] at he
  exact he

include o in
theorem exists_boundaryIdentifications (f : BordismIsoClass (outgoingRegions boundaryModel σ).restriction
    hermitianData A B) :
    ∃ (P : RegionWithBundle action G) (a : ComponentMaps Φ A P) (b : ComponentMaps Φ B P),
      (outgoingRegions boundaryModel σ).realization.Represents forgetArrow f a b ∧
        IdentifiesBoundary boundaryModel σ a b := by
  obtain ⟨m,c,rfl⟩ := presentation f
  let x := pull Φ c ((outgoingRegions boundaryModel σ).realization.boundaryMaps m)
  have hx : Spacetime.Outgoing boundaryModel σ (downValues Φ x) :=
    Spacetime.Outgoing.relabel o m.index.boundaryIdentifications c
  refine ⟨_,forgetArrow.outgoing (A := A) (ComponentMaps.right Φ x),ComponentMaps.left Φ x,?_,?_⟩
  · unfold Realization.Represents
    rw [forgetArrow.in_out,join_split]
    exact (outgoingRegions boundaryModel σ).realization.representsOutgoing_present m c
  · apply (outgoing_iff o).mp
    rw [forgetArrow.in_out,join_split]
    exact hx

end Wormholes.Spatial.Germ.RegionWithBundle
