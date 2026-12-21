module

public import Wormholes.SourceHigherRegions
public import Wormholes.SourceHermitianBoundary
public import Wormholes.RelabeledLimit

/-!
# A cylinder with one boundary identified by u (Definition 4.6)

Let u : B ⟶ D be any unitary isomorphism of spatial 𝓧-manifolds.
There are two families of bordisms B ⟶ D with parameter t > 0.

* `cylinderRelabelOutgoing` uses the time translations at B. The identification
  of the outgoing D with the final slice uses u⁻¹.
* `cylinderRelabelIncoming` uses the time translations at D. The identification
  of the incoming B with the initial slice uses u.

Both operators tend strongly to û as t ↓ 0 by (4.8), on every
vector. The bordisms for t > 0 can differ, since u need not
intertwine the chosen time translations. `BoundaryGermLimit` in
SourceBoundaryGermLimit is the separate geometric limit of the boundary identifications.

-/

@[expose] public noncomputable section

namespace Wormholes.Source.HigherSheaf

open CategoryTheory Opposite
open Wormholes.Spatial.Germ
open Coherent
open scoped unitInterval


universe uManifold uVector uModel uSource
variable {VectorSpace : Type uVector} {ModelSpace : Type uModel} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}

universe uBoundary
open TopologicalSpace SmoothStack SmoothStack.GermRep SmoothStack.GermRep.Bordism
variable (X : HigherSheaf.{uManifold,uVector,uModel,uSource} smoothModel)

universe uState uOtherState uSum
variable {X} {boundaryModel : Set ModelSpace} {topologies :
  SourceTopology.{uManifold,uVector,uModel,uSource,uBoundary} X}
open UnitaryStructure.Translations
open Wormholes.Spatial Outward


namespace UnitaryGeometry

variable (geometry : UnitaryGeometry boundaryModel topologies) [LocallyCompactSpace ModelSpace]
local notation "Bord" => geometry.unitary.category
local notation "cylinders" => geometry.translations.cylinders

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000


open Filter
open scoped Topology
open Outward.ComponentMaps
variable {geometry} {B D : geometry.Boundaries} {t : ℝ}

abbrev cylinderRelabelOutgoing (u : B ⟶ D) (t : ℝ) : geometry.Bordism B D :=
  Outward.relabelOutgoing geometry.unitary.data u ((cylinders).cyl B t)

/-- The boundary identifications of u ∘ C_B(t) for sufficiently small t > 0. -/
theorem cylinderRelabelOutgoing_rep (u : B ⟶ D) (ht : 0 < t) (h : geometry.translations.Short B t) :
    RepresentsBordism geometry.unitary.forgetArrowOfTime (cylinderRelabelOutgoing (geometry := geometry) u t)
      ((shortCylinders h).incomingMap (shortCylinders h).parts)
      (reindexEdges (Groupoid.inv u) ((shortCylinders h).outgoingMap (shortCylinders h).parts)) := by
  unfold cylinderRelabelOutgoing
  erw [geometry.translations.cylinders_pos B ht,geometry.translations.atTime_short ht h]
  apply ((shortCylinders h).rep geometry.unitary.reverses).relabelOutgoing
  unfold reindexEdges
  erw [← pull_comp,Groupoid.comp_inv,pull_id]

variable {ζ : X.Closed → ℂ} {hζ : geometry.Axioms ζ} (𝒵 : geometry.QFT.{_,_,_,_,_,uState} hζ)

/-- The unitary û agrees with the operator obtained from the
bordisms u ∘ C_B(t), t > 0, without assuming that u commutes with
time translations. -/
theorem relabel_eq (u : B ⟶ D) :
    letI := geometry.topology
    𝒵.map u = 𝒵.evolution.relabel ((Bord).bordismGluing.action (cylinders).toCylinders geometry.thermal
      (cylinders).stable) u := by
  let _ := geometry.topology
  exact 𝒵.map_eq_relabel _ u

theorem tendsto_cylinderRelabelOutgoing (u : B ⟶ D) :
    letI := geometry.topology
    𝒵.StrongLimit u (cylinderRelabelOutgoing (geometry := geometry) u) := by
  let _ := geometry.topology
  exact 𝒵.strongLimit_post ((Bord).bordismGluing.action (cylinders).toCylinders geometry.thermal
    (cylinders).stable) u

/-- Only a neighborhood of t = 0 from above is relevant. Any family
with this short-cylinder representative has the same strong limit. -/
theorem tendsto_of_shortCylinder (u : B ⟶ D) (f : ℝ → geometry.Bordism B D)
    (hf : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ h : geometry.translations.Short B t,
      RepresentsBordism geometry.unitary.forgetArrowOfTime (f t) ((shortCylinders h).incomingMap
        (shortCylinders h).parts)
        (reindexEdges (Groupoid.inv u) ((shortCylinders h).outgoingMap (shortCylinders h).parts))) :
    letI := geometry.topology
    𝒵.StrongLimit u f := by
  let _ := geometry.topology
  apply 𝒵.strongLimit_congr (tendsto_cylinderRelabelOutgoing 𝒵 u)
  filter_upwards [hf,self_mem_nhdsWithin] with t ht hp
  obtain ⟨h,k⟩ := ht
  exact (cylinderRelabelOutgoing_rep (geometry := geometry) u hp h).eq k

/-- The same identification, using the time action on the target. -/
abbrev cylinderRelabelIncoming (u : B ⟶ D) (t : ℝ) : geometry.Bordism B D :=
  Outward.relabelIncoming geometry.unitary.data (Groupoid.inv u) ((cylinders).cyl D t)

theorem cylinderRelabelIncoming_rep (u : B ⟶ D) (ht : 0 < t) (h : geometry.translations.Short D t) :
    RepresentsBordism geometry.unitary.forgetArrowOfTime (cylinderRelabelIncoming (geometry := geometry) u t)
      (reindexEdges u ((shortCylinders h).incomingMap (shortCylinders h).parts))
        ((shortCylinders h).outgoingMap (shortCylinders h).parts) := by
  unfold cylinderRelabelIncoming
  erw [geometry.translations.cylinders_pos D ht,geometry.translations.atTime_short ht h]
  apply ((shortCylinders h).rep geometry.unitary.reverses).relabelIncoming
  unfold reindexEdges
  erw [← pull_comp,Groupoid.inv_comp,pull_id]

theorem tendsto_cylinderRelabelIncoming (u : B ⟶ D) :
    letI := geometry.topology
    𝒵.StrongLimit u (cylinderRelabelIncoming (geometry := geometry) u) := by
  let _ := geometry.topology
  apply 𝒵.strongLimit_congr
    (𝒵.strongLimit_pre ((Bord).bordismGluing.action (cylinders).toCylinders geometry.thermal
      (cylinders).stable) u)
  exact Eventually.of_forall fun t =>
    (Bord).bordismGluing.pre_eq (cylinders).toCylinders geometry.thermal (cylinders).stable (Groupoid.inv u)
      ((cylinders).cyl D t)

variable (geometry) (B : geometry.Boundaries) {Y : Boundary.{uBoundary} (Slice X.pathGroupoids boundaryModel)}

/-- Give each component of the target the transported Hermitian
structure, using the permutation of components of the 𝓧-isomorphism. -/
abbrev transported (u : (Boundary.map geometry.unitary.forgetHermitian).obj B ⟶ Y) : geometry.Boundaries :=
  HermitianObject.target geometry.unitary.hermitian.transport B u

abbrev liftXIso (u : (Boundary.map geometry.unitary.forgetHermitian).obj B ⟶ Y) :
    B ⟶ geometry.transported B u :=
  HermitianObject.lift geometry.unitary.hermitian.transport B u

omit [LocallyCompactSpace ModelSpace] in
theorem liftXIso_underlying (u : (Boundary.map geometry.unitary.forgetHermitian).obj B ⟶ Y) :
    (Boundary.map geometry.unitary.forgetHermitian).map (geometry.liftXIso B u) = u :=
  HermitianObject.forget_lift geometry.unitary.hermitian.transport B u

/-- For an arbitrary spatial 𝓧-isomorphism, the limit is the map
induced by its unitary lift to the transported Hermitian structures. -/
theorem tendsto_xIso (u : (Boundary.map geometry.unitary.forgetHermitian).obj B ⟶ Y) :
    letI := geometry.topology
    𝒵.StrongLimit (geometry.liftXIso B u) (cylinderRelabelOutgoing (geometry := geometry)
      (geometry.liftXIso B u)) :=
  tendsto_cylinderRelabelOutgoing 𝒵 (geometry.liftXIso B u)

end UnitaryGeometry
end Wormholes.Source.HigherSheaf
