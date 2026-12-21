module

public import Wormholes.BUCompareBoundaryIdentifications
public import Wormholes.BURepresentation

/-!
# When does the action of boundary isomorphisms factor through m?

Here m sends unitary isomorphisms into a groupoid and respects
composition. This is an auxiliary criterion. For f ∶ A → A with
m(f) = 1, compare the real parts of ζ on the traces of C_A(s)
and f ∘ C_A(s) at one s > 0. Equality for all such f is equivalent
to the action in 𝒞_BU depending only on m. We prove the same
equivalence for the action in a given functorial QFT.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

open Filter
open scoped Topology

open CategoryTheory

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (partitionFunction : PartitionFunction reflection) (symmetricLaws : boundaryOps.SymmetricLaws)
    (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (traceFolds : bordisms.TraceFolds) {A B : Obj}

local notation "boundaryAction" => boundaryGeometry.action
local notation "ketBoundaryIsos" => symmetricLaws.ketBoundaryIsos

variable {C : Type*} [Groupoid C] (Y : Obj → C)
  (m : ∀ {X W}, boundaryOps.Iso X W → (Y X ⟶ Y W))
  (hc : ∀ {X W disjointUnion} (u : boundaryOps.Iso W disjointUnion) (v : boundaryOps.Iso X W),
    m (boundaryOps.comp u v) = m v ≫ m u)
  (s : ℝ) (hs : 0 < s)

/-- The real part of ζ on the closed cylinder is unchanged by f ∈ ker m at this s. -/
def ThermalKernel (A : Obj) : Prop :=
  ∀ f : boundaryOps.Iso A A, m f = 𝟙 (Y A) →
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post f (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re

include hc

include boundaryGeometry in
theorem map_boundary_id (A : Obj) : m (boundaryOps.ident A) = 𝟙 (Y A) := by
  apply (cancel_mono (m (boundaryOps.ident A))).mp
  rw [← hc, boundaryGeometry.carrier.ident_comp, Category.id_comp]

include boundaryGeometry in
theorem relativeIso_in_kernel (u v : boundaryOps.Iso A B) (he : m u = m v) :
    m (boundaryOps.comp ((boundaryAction).inv v) u) = 𝟙 (Y A) := by
  rw [hc, he, ← hc, (boundaryAction).inv_comp, map_boundary_id boundaryGeometry Y m hc]

include boundaryGeometry in
theorem thermalKernel_iff_relative (A : Obj) :
    ThermalKernel partitionFunction Y m s A ↔
      ∀ ⦃W⦄ (u v : boundaryOps.Iso A W), m u = m v →
      (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.comp ((boundaryAction).inv v) u)
        (cylinders.cyl A s)))).re =
        (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re := by
  constructor
  · exact fun h _ u v he => h _ (relativeIso_in_kernel boundaryGeometry Y m hc u v he)
  · intro h u he
    have hi : (boundaryAction).inv (boundaryOps.ident A) = boundaryOps.ident A := by
      have ht := (boundaryAction).inv_comp (boundaryOps.ident A)
      rw [boundaryGeometry.carrier.comp_ident] at ht
      exact ht
    have ht := h u (boundaryOps.ident A) (he.trans (map_boundary_id boundaryGeometry Y m hc A).symm)
    rw [hi, boundaryGeometry.carrier.ident_comp] at ht
    exact ht

universe w j

include hs traceFolds boundaryGeometry symmetricLaws

attribute [local irreducible] CBU.embedding

theorem thermalKernel_iff_cbu (A : Obj) :
    ThermalKernel partitionFunction Y m s A ↔
      ∀ ⦃W⦄ (u v : boundaryOps.Iso A W), m u = m v →
        CBU.embedding.{w}.map ((ketBoundaryIsos).postArrow partitionFunction symmetricLaws.glue traceFolds u) =
          CBU.embedding.{w}.map ((ketBoundaryIsos).postArrow partitionFunction symmetricLaws.glue traceFolds v) := by
  rw [thermalKernel_iff_relative partitionFunction boundaryGeometry Y m hc s A]
  constructor
  · intro h W u v he
    exact congrArg CBU.embedding.map ((postArrow_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry
      traceFolds u v s hs).mpr (h u v he))
  · intro h W u v he
    exact (postArrow_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry traceFolds u v s hs).mp
      (CBU.embedding.map_injective (h u v he))

theorem thermalKernel_iff_map (𝒵 : FunctorialQFT.{j} boundaryOps partitionFunction) (A : Obj) :
    ThermalKernel partitionFunction Y m s A ↔
      ∀ ⦃W⦄ (u v : boundaryOps.Iso A W), m u = m v → ∀ x, 𝒵.map u x = 𝒵.map v x := by
  rw [thermalKernel_iff_relative partitionFunction boundaryGeometry Y m hc s A]
  exact ⟨fun h _ u v he => (map_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry traceFolds 𝒵
    u v s hs).mpr (h u v he),
    fun h _ u v he => (map_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry traceFolds 𝒵 u v s
      hs).mp (h u v he)⟩

end Wormholes.TracePairingData
