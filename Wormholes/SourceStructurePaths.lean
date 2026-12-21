module

public import Wormholes.SourceHigherIdentifications
public import Wormholes.SourceContinuousGerm

/-!
# Varying a local diffeomorphism and its identification of 𝓧-structures

Fix (M,x) and (N,y). The representative (f,p) consists of a smooth
local diffeomorphism f : M ⟶ N and a path p : x ⇝ f* y in 𝓧(M).
`toPathClass` keeps f and passes to [p] relative to the endpoints.
`StructurePathTopology` topologizes the pairs. `maps` gives the
quotient topology on 𝓧-preserving local diffeomorphisms.

If a topology is already given on the latter, pull it back to the
pairs. `maps_ofMaps` proves that the quotient recovers the given
topology. For germs we take a further quotient over neighborhoods.
These choices describe variation of the identifications implicit
in §3.1. Axiom 4.4 itself refers to variation of the structures on
a fixed closed manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped Topology


universe u v h r
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe w
open TopologicalSpace SmoothStack SmoothStack.GermRep
variable (X : HigherSheaf.{u,v,h,r} smoothModel)


/-- A representative (f,p) before taking the homotopy class of p. -/
abbrev LocalDiffeomorphWithPath (M N : X.pathGroupoids.XManifold) :=
  Σ f : M.base ⟶ N.base, X.StructurePath (M := M) (N := N) f

def toPathClass (M N : X.pathGroupoids.XManifold) (a : X.LocalDiffeomorphWithPath M N) : M ⟶ N :=
  X.xLocalDiffeomorph a.1 a.2

theorem toPathClass_surjective (M N : X.pathGroupoids.XManifold) :
    Function.Surjective (X.toPathClass M N) := by
  intro a
  obtain ⟨p,hp⟩ := X.exists_structurePath a
  exact ⟨⟨_,p⟩,hp⟩

/-- The topology for varying (f,p) with the two 𝓧-manifolds fixed. -/
structure StructurePathTopology where
  onRepresentatives : ∀ M N, TopologicalSpace (X.LocalDiffeomorphWithPath M N)

namespace StructurePathTopology
variable {X}

def maps (τ : X.StructurePathTopology) : X.pathGroupoids.XLocalDiffeomorphTopology where
  hom M N := TopologicalSpace.coinduced (X.toPathClass M N) (τ.onRepresentatives M N)

def ofMaps (τ : X.pathGroupoids.XLocalDiffeomorphTopology) : X.StructurePathTopology where
  onRepresentatives M N := TopologicalSpace.induced (X.toPathClass M N) (τ.hom M N)

theorem maps_ofMaps (τ : X.pathGroupoids.XLocalDiffeomorphTopology) :
    (ofMaps (X := X) τ).maps = τ := by
  have e : (ofMaps (X := X) τ).maps.hom = τ.hom := by
    funext M N
    let _ := τ.hom M N
    apply TopologicalSpace.ext
    funext s
    apply propext
    change IsOpen[TopologicalSpace.coinduced (X.toPathClass M N) (TopologicalSpace.induced
      (X.toPathClass M N) (τ.hom M N))] s ↔ IsOpen s
    rw [isOpen_coinduced,isOpen_induced_iff]
    constructor
    · rintro ⟨t,ht,he⟩
      exact Set.preimage_injective.mpr (X.toPathClass_surjective M N) he ▸ ht
    · exact fun h => ⟨s,h,rfl⟩
  exact congrArg (fun f => XLocalDiffeomorphTopology.mk f) e

variable (τ : X.StructurePathTopology)
open XLocalDiffeomorphTopology

theorem continuous_toPathClass (M N : X.pathGroupoids.XManifold) :
    Continuous[τ.onRepresentatives M N,τ.maps.hom M N] (X.toPathClass M N) :=
  continuous_coinduced_rng

/-- A test for continuity out of the space of germs using the original
local diffeomorphisms and paths on any representing neighborhood. -/
theorem continuous_iff_germs {S : X.pathGroupoids.GermRep} {N : X.pathGroupoids.XManifold}
    {Y : Type*} [TopologicalSpace Y] (f : GermInto S N → Y) :
    Continuous[τ.maps.onGerms S N,inferInstance] f ↔
      ∀ U, Continuous[τ.onRepresentatives _ _,inferInstance]
        (fun x => f (toGerm S N U (X.toPathClass (part S.ambient U.val) N x))) := by
  rw [τ.maps.continuous_iff_germs]
  exact forall_congr' fun _ => continuous_coinduced_dom

/-- A sufficient test for continuity of time translations near zero.
It suffices to exhibit continuously varying representatives (f_t,p_t)
on a single neighborhood of the initial slice. -/
theorem continuousGerm_of_paths {SpatialFactor : Type u} [TopologicalSpace SpatialFactor]
    {N : X.pathGroupoids.XManifold}
    {timeCoordinate : N.base.TimeCoordinate SpatialFactor} (translations : LocalTimeTranslations (sources :=
      X.pathGroupoids) N timeCoordinate)
    {V : Set ℝ} (hv : V ∈ 𝓝 0) (U : DomainNeighborhood translations.zeroSlice)
    (f : V → X.LocalDiffeomorphWithPath (part N U.val) N)
    (hf : Continuous[inferInstance,τ.onRepresentatives _ _] f)
    (hr : ∀ s, translations.Translates s.val (enter N U.val) (X.toPathClass _ _ (f s))) :
    translations.ContinuousGerm τ.maps := by
  let _ := τ.onRepresentatives (part N U.val) N
  let _ := τ.maps.hom (part N U.val) N
  exact LocalTimeTranslations.continuousGerm_of_localDiffeomorphisms hv U (X.toPathClass _ _ ∘ f)
    ((τ.continuous_toPathClass _ _).comp hf) hr

end StructurePathTopology
end Wormholes.Source.HigherSheaf
