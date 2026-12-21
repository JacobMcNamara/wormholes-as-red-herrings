module

public import Wormholes.BURelabeledCylinderTrace
public import Wormholes.BUOneCylinderQFT
public import Wormholes.BoundaryMultiplier

/-!
# Comparing two unitary isomorphisms u, v ∶ A → B

Apply u and v at the outgoing end of C_A(s/2). By (3.32) the
squared Hilbert–Schmidt distance between the two kets is twice
the difference of the real parts of ζ on the two closed manifolds

    tr_Bord C_A(s),    tr_Bord ((v⁻¹ ∘ u) ∘ C_A(s)).

At any one s > 0 this detects equality of the induced morphisms
in 𝒞_BU^vN, and equality of the two QFT operators.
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

include symmetricLaws boundaryGeometry in
theorem post_cylinder_sub_norm_sq (u v : boundaryOps.Iso A B) (s : ℝ) (hs : 0 < s) :
    ‖bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A (s/2))) - bordisms.ket
      partitionFunction (boundaryOps.post v (cylinders.cyl A (s/2)))‖ ^ 2 =
      2 * ((partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re -
        (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.comp ((boundaryAction).inv v) u)
          (cylinders.cyl A s)))).re) := by
  have he := (boundaryAction).post_cylinder_norm_sq partitionFunction (boundaryOps.comp ((boundaryAction).inv v) u) (half_pos hs)
  rw [add_halves, (boundaryAction).comp] at he
  rw [← ((ketBoundaryIsos).postUnitary partitionFunction A ((boundaryAction).inv v)).norm_map, map_sub, (ketBoundaryIsos).postUnitary_ket,
    (ketBoundaryIsos).postUnitary_ket, (boundaryAction).post_inv_post]
  exact he

include symmetricLaws boundaryGeometry in
theorem post_cylinder_eq_iff_trace (u v : boundaryOps.Iso A B) (s : ℝ) (hs : 0 < s) :
    bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A (s/2))) =
      bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A (s/2))) ↔
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.comp ((boundaryAction).inv v) u)
      (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, post_cylinder_sub_norm_sq partitionFunction
    symmetricLaws boundaryGeometry u v s hs,
    mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0), sub_eq_zero, eq_comm]

include traceFolds

theorem postArrow_eq_iff_trace (u v : boundaryOps.Iso A B) (s : ℝ) (hs : 0 < s) :
    (ketBoundaryIsos).postArrow partitionFunction symmetricLaws.glue traceFolds u =
      (ketBoundaryIsos).postArrow partitionFunction symmetricLaws.glue traceFolds v ↔
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.comp ((boundaryAction).inv v) u)
      (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re := by
  rw [← post_cylinder_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry u v s hs,
    ← (ketBoundaryIsos).postFamily_ket, ← (ketBoundaryIsos).postFamily_ket]
  constructor
  · intro he
    have hh : (ketBoundaryIsos).postFamily partitionFunction u = (ketBoundaryIsos).postFamily partitionFunction v := congrArg Subtype.val he
    rw [hh]
  · intro he
    exact Subtype.ext (inBicommutant_ext_one_cyl partitionFunction traceFolds cylinders ((ketBoundaryIsos).postFamily_mem
      partitionFunction symmetricLaws.glue traceFolds u)
      ((ketBoundaryIsos).postFamily_mem partitionFunction symmetricLaws.glue traceFolds v) _ (half_pos hs) he)

include symmetricLaws in
theorem map_eq_iff_trace (𝒵 : FunctorialQFT boundaryOps partitionFunction) (u v : boundaryOps.Iso A B) (s : ℝ)
    (hs : 0 < s) :
    (∀ x, 𝒵.map u x = 𝒵.map v x) ↔
    (partitionFunction.ζ (bordisms.bordismTrace (boundaryOps.post (boundaryOps.comp ((boundaryAction).inv v) u)
      (cylinders.cyl A s)))).re =
      (partitionFunction.ζ (bordisms.bordismTrace (cylinders.cyl A s))).re :=
  (𝒵.map_eq_one_cylinder_iff symmetricLaws boundaryGeometry traceFolds u v _ (half_pos hs)).trans
    (post_cylinder_eq_iff_trace partitionFunction symmetricLaws boundaryGeometry u v s hs)

end Wormholes.TracePairingData
