module

public import Wormholes.SpatialScalarAxioms

/-!
# Representatives of S¹_β × B for β > 0 (B.26)

For each B choose one underlying manifold. Ask for a continuous
family of 𝓧-structures on it representing tr_Bord(C_B(β)).
The gluing first changes the outgoing boundary identification by
θ_B as in (3.28). We deduce continuity of the 𝓧-isomorphism class
in the final topology, before applying ζ.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

universe i j
variable {RegionIndex : Type i} [Groupoid.{j} RegionIndex] {boundaryFunctor :
  RegionIndex ⥤ Boundary.{w} Component}
  {M N Q S : E}

open ComponentMaps

namespace Realization

variable {regionData : Realization boundaryFunctor componentFunctor} {forgetArrow :
  ForgetArrowOfTime hermitianData componentFunctor}
  {hermitianLaws : hermitianData.HermitianLaws} {regionConjugation : RegionConjugation boundaryFunctor
    (Boundary.map hermitianData.bar)}
local notation "θ" => Boundary.twist hermitianData.twistIso
variable {unionData : Union boundaryFunctor}
universe l n z
variable {I : Type l} {X₀ : I → Type n} {Closed : Type z} [Star Closed] [CommMonoid Closed]
  {assembly : regionData.Assembly forgetArrow hermitianLaws regionConjugation unionData}

open GeometricAmplitude

namespace ClosedRepresentatives

variable (U₀ : ClosedRepresentatives boundaryFunctor hermitianData X₀) (C₀ : assembly.ClosedModel Closed)
  [∀ i, TopologicalSpace (X₀ i)]
  {ζ : ∀ i, X₀ i → ℂ}

variable (K : (assembly.bordismGluing C₀).bordisms.Cylinders)

structure CylinderTraceRepresentatives where
  manifold : Boundary.{w} Component → I
  xStructure : ∀ A, ℝ → X₀ (manifold A)
  continuous : ∀ A, ContinuousOn (xStructure A) (Set.Ioi (0 : ℝ))
  /-- Use (3.28) to express the ordinary trace as the super-trace
  after inserting θ_A at the outgoing boundary. -/
  isSupertrace : ∀ A s (hs : 0 < s), regionData.IsSupertrace forgetArrow (relabelOutgoing hermitianData (θ A)
    (K.atTime A s hs))
    (U₀.asClosed (manifold A) (xStructure A s))

variable {U₀ C₀ K} (T₀ : U₀.CylinderTraceRepresentatives C₀ K)

theorem CylinderTraceRepresentatives.trace_eq (A : Boundary.{w} Component) (s : ℝ) (hs : 0 < s) :
    U₀.value C₀ (T₀.manifold A) (T₀.xStructure A s) =
      (assembly.bordismGluing C₀).bordisms.bordismTrace (K.atTime A s hs) :=
  congrArg C₀.identify
    ((ClosedUnderSupertrace.supertrace_eq_iff assembly.closedUnderSupertrace).mpr (T₀.isSupertrace A s hs)).symm

include T₀ in
theorem CylinderTraceRepresentatives.thermal :
    letI := finalTopology (U₀.value C₀)
    K.Thermal :=
  K.thermal_of_representatives (U₀.value C₀) T₀.manifold T₀.xStructure T₀.continuous T₀.trace_eq

end ClosedRepresentatives

end Realization

end Wormholes.Spatial.Germ.Outward
