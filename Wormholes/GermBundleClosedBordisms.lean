module

public import Wormholes.GermBundleOutgoingRegions
public import Wormholes.GermBundleSum

/-!
# The empty manifold and closed manifolds with a discrete principal bundle

Both boundary families can be empty precisely when the frontier
of the region is empty. Isomorphisms must preserve the 𝓧-structure
and include the equivariant isomorphism of bundles.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Set CategoryTheory Outward Outward.ComponentMaps
open scoped Manifold

universe u v h w z t

variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (Spacetime.spaces.{u} smoothModel)} {action :
    Action (Spacetime.rule smoothModel) sheaves}
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle action G}
  {U V : RegionWithBundle action G} {boundaryModel : Set ModelSpace} {σ : ∀ i : N,
    Sides (Φ.obj i).base.region.carrier}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}

theorem identifiesEmptyBoundary_iff (a b : ComponentMaps Φ (Boundary.empty.{z} N) U) :
    IdentifiesBoundary boundaryModel σ a b ↔ frontier U.base.region.carrier = ∅ :=
  Spacetime.identifiesEmptyBoundary_iff (Φ := Φ ⋙ forget action G) (boundaryModel := boundaryModel) (σ := σ)
    (downValues Φ a) (downValues Φ b)

variable (o : Spacetime.RespectsArrowOfTime (baseInterface forgetArrow) σ)

include o in
theorem represents_closed (boundaryModel : Set ModelSpace) (U : RegionWithBundle action G)
    (hf : frontier U.base.region.carrier = ∅) :
    ∃! x : BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N),
      (outgoingRegions boundaryModel σ).realization.Represents forgetArrow x (nil Φ U) (nil Φ U) := by
  obtain ⟨x,hx⟩ := represents_of_identifiesBoundary o (boundaryModel := boundaryModel)
    ((identifiesEmptyBoundary_iff (nil.{z} Φ U) (nil Φ U)).mpr hf)
  exact ⟨x,hx,fun _ hy => hy.eq hx⟩

def closedBordism (boundaryModel : Set ModelSpace) (U : RegionWithBundle action G)
    (hf : frontier U.base.region.carrier = ∅) :
    BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData (Boundary.empty.{z} N)
      (Boundary.empty N) :=
  (represents_closed o boundaryModel U hf).exists.choose

theorem closedBordism_rep (boundaryModel : Set ModelSpace) (U : RegionWithBundle action G)
    (hf : frontier U.base.region.carrier = ∅) :
    (outgoingRegions boundaryModel σ).realization.Represents forgetArrow (closedBordism.{u,v,h,w,z,t} o
      boundaryModel U hf) (nil Φ U) (nil Φ U) :=
  (represents_closed o boundaryModel U hf).exists.choose_spec

theorem closedBordism_eq_iff (boundaryModel : Set ModelSpace) (hu : frontier U.base.region.carrier = ∅)
    (hv : frontier V.base.region.carrier = ∅) :
    closedBordism.{u,v,h,w,z,t} o boundaryModel U hu = closedBordism o boundaryModel V hv ↔
      Nonempty (U ≅ V) := by
  rw [(closedBordism_rep o boundaryModel U hu).eq_iff (closedBordism_rep o boundaryModel V hv)]
  exact ⟨fun ⟨i,_⟩ => ⟨i⟩,fun ⟨i⟩ => ⟨i,post_nil _,post_nil _⟩⟩

include o in
theorem initial_empty (boundaryModel : Set ModelSpace) :
    ∃ x, (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).realization.InitialEmpty forgetArrow x := by
  have hf : frontier (empty action G).base.region.carrier = ∅ := frontier_empty
  exact ⟨closedBordism o boundaryModel (empty action G) hf,empty action G,closedBordism_rep o boundaryModel
    (empty action G) hf,
    fun T => ⟨⟨fromEmpty T⟩,⟨empty_ext⟩⟩⟩

end Wormholes.Spatial.Germ.RegionWithBundle
