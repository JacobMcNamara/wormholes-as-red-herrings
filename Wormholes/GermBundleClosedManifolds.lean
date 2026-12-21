module

public import Wormholes.GermBundleOutgoingRegions
public import Wormholes.GermBundleIso
public import Wormholes.GermSpacetimeClasses

/-!
# Closed 𝓧-manifolds with a discrete principal bundle

For a compact manifold without boundary take the whole manifold as
the region. There are no boundary components to identify. Two such
manifolds give the same bordism ∅ ⟶ ∅ precisely when there is an
𝓧-isomorphism between them together with an isomorphism of bundles
over it.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Set CategoryTheory Outward
open Spacetime (spaces rule Compact)

universe u v h w z t
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} (pullbacks : Pullbacks (rule smoothModel)
    sheaves)
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle pullbacks.action G}
  (hermitianData : Boundary.HermitianData N) (boundaryModel : Set ModelSpace) (σ : ∀ i : N,
    Sides (Φ.obj i).base.region.carrier)

abbrev Global (G : Type t) [Group G] (X : Compact smoothModel) :=
  Σ x : Spacetime.Global sheaves X, LocalSystem G (Spacetime.whole pullbacks X x).region.carrier

abbrev ClosedXManifold (G : Type t) [Group G] :=
  Σ X : Compact smoothModel, Global pullbacks G X

def whole (X : Compact smoothModel) (x : Global pullbacks G X) : RegionWithBundle pullbacks.action G :=
  ⟨Spacetime.whole pullbacks X x.1, x.2⟩

theorem whole_model (P : RegionWithBundle pullbacks.action G) (h : frontier P.base.region.carrier = ∅) :
    ∃ X : Compact smoothModel, ∃ x : Global pullbacks G X, Nonempty (whole pullbacks X x ≅ P) := by
  obtain ⟨X, x, ⟨i⟩⟩ := Spacetime.whole_model pullbacks P.base h
  obtain ⟨Q, e, _⟩ := exists_iso P i
  exact ⟨X, ⟨x, Q⟩, ⟨e⟩⟩

def emptyBoundaryMaps (P : RegionWithBundle pullbacks.action G) : ComponentMaps Φ (closedBoundary.{z}
    hermitianData) P := by
  rintro (i | i) <;> exact PEmpty.elim i

theorem emptyBoundaryMaps_eq {P : RegionWithBundle pullbacks.action G} (a b : ComponentMaps Φ
    (closedBoundary.{z} hermitianData) P) :
    a = b := by
  funext i
  rcases i with i | i <;> exact PEmpty.elim i

def closedRegion (X : Compact smoothModel) (x : Global pullbacks G X) : OutgoingRegion.{u,v,h,w,z,t}
    boundaryModel σ where
  region := whole pullbacks X x
  boundary := closedBoundary hermitianData
  boundaryMaps := emptyBoundaryMaps pullbacks hermitianData _
  boundaryIdentifications := by
    let A := Spacetime.closedRegion.{u,v,h,w,z} (Φ := Φ ⋙ forget pullbacks.action G) pullbacks hermitianData
      boundaryModel σ X x.1
    have he : downValues Φ (emptyBoundaryMaps pullbacks hermitianData (whole pullbacks X x)) =
      A.boundaryMaps := Spacetime.emptyBoundaryMaps_eq pullbacks hermitianData _ _
    erw [he]
    exact A.boundaryIdentifications

theorem closed_frontier (Y : (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).Item)
    (p : closedBoundary hermitianData ⟶ (outgoingRegions boundaryModel σ).restriction.obj Y) :
    frontier Y.index.region.base.region.carrier = ∅ := by
  rw [Y.index.boundaryIdentifications.boundary]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, _⟩ := mem_iUnion.mp hx
  obtain ⟨j | j, _⟩ := p.indexEquiv.surjective i <;> exact PEmpty.elim j

def closedRepresentatives : Realization.ClosedRepresentatives (outgoingRegions.{u,v,h,w,z,t} boundaryModel
    σ).restriction hermitianData
    (Global pullbacks G) where
  region X x := (outgoingRegions boundaryModel σ).item (closedRegion pullbacks hermitianData boundaryModel σ X x)
  boundaryIso _ _ := 𝟙 _
  covers := by
    intro Y p
    obtain ⟨X, x, ⟨e⟩⟩ := whole_model pullbacks Y.index.region (closed_frontier pullbacks hermitianData
      boundaryModel σ Y p)
    exact ⟨X, x, ⟨⟨e, p, emptyBoundaryMaps_eq pullbacks hermitianData _ _⟩⟩⟩

theorem asClosed_eq_iff (X Y : Compact smoothModel) (x : Global pullbacks G X) (y : Global pullbacks G Y) :
    (closedRepresentatives.{u,v,h,w,z,t} pullbacks hermitianData boundaryModel σ).asClosed X x =
      (closedRepresentatives pullbacks hermitianData boundaryModel σ).asClosed Y y ↔
      Nonempty (whole pullbacks X x ≅ whole pullbacks Y y) := by
  unfold Realization.ClosedRepresentatives.asClosed
  rw [closed_present_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨e.iso⟩
  · rintro ⟨e⟩
    exact ⟨⟨e, 𝟙 _, emptyBoundaryMaps_eq pullbacks hermitianData _ _⟩⟩

def toClosed (x : ClosedXManifold pullbacks G) : BordismIsoClass (outgoingRegions.{u,v,h,w,z,t} boundaryModel
    σ).restriction hermitianData
    (Boundary.empty N) (Boundary.empty N) :=
  (closedRepresentatives pullbacks hermitianData boundaryModel σ).asClosed x.1 x.2

theorem toClosed_surjective :
    Function.Surjective (toClosed.{u,v,h,w,z,t} pullbacks hermitianData boundaryModel σ) := by
  intro t
  obtain ⟨Y, p, rfl⟩ := presentation t
  obtain ⟨X, x, h⟩ := (closedRepresentatives pullbacks hermitianData boundaryModel σ).covers Y p
  exact ⟨⟨X, x⟩, (closed_present_iff _ _).mpr h⟩

end Wormholes.Spatial.Germ.RegionWithBundle
