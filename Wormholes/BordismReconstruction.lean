module

public import Wormholes.BordismSewing
public import Wormholes.QFTComparison
public import Wormholes.UnitaryReconstruction

/-!
# Existence, uniqueness and invariant states from the bordism identities
-/

@[expose] public noncomputable section

namespace Wormholes

universe u v r a i h h'
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]

open TracePairingData
namespace Bordisms
variable {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (Y : Diagrams boundaryGeometry)

namespace Diagrams

variable (partitionFunction : PartitionFunction bordisms.reflection)

include Y in
/-- Existence using the Hilbert space completion of the algebraic tensor
product. No nonempty boundary needs an identity bordism. -/
theorem existence : Nonempty (FunctorialQFT.{max v r} boundaryOps partitionFunction) := by
  obtain ⟨M⟩ := Y.laws.unitary_existence partitionFunction boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws boundaryGeometry.carrier.triangles
    boundaryGeometry.carrier.swap_invol Y.dualityOnCylinderPairs boundaryGeometry.carrier.pentagon
      boundaryGeometry.carrier.hexagon
  exact ⟨M.toFunctorialQFT⟩

variable {partitionFunction} (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction)
  (𝒵₂ : FunctorialQFT.{h'} boundaryOps partitionFunction)

/-- A closed manifold M sends 1 ∈ ℂ to ζ(M). -/
theorem closed_value (x : Closed) :
    𝒵₁.evolution.emptyUnitary (𝒵₁.evolution.op (bordisms.closed.symm x) 𝒵₁.evolution.one) =
      partitionFunction.ζ x := by
  have h := 𝒵₁.evolution.scalar (bordisms.closed.symm x)
  change 𝒵₁.evolution.op (bordisms.closed.symm x) = partitionFunction.ζ (bordisms.closed (bordisms.closed.symm
    x)) •
    ContinuousLinearMap.id ℂ (𝒵₁.evolution.stateSpace bordisms.empty) at h
  erw [h, bordisms.closed.apply_symm_apply]
  change 𝒵₁.evolution.emptyUnitary (partitionFunction.ζ x • 𝒵₁.evolution.emptyUnitary.symm (1 : ℂ)) = _
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, mul_one]

include Y

theorem uniqueness : Nonempty (𝒵₁.Iso 𝒵₂) :=
  𝒵₁.uniqueness 𝒵₂ Y.laws.toGluingIdentities boundaryGeometry.twistLaws

theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ A, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action A) :=
  𝒵₁.invariance Y.laws.toGluingIdentities boundaryGeometry.twistLaws

theorem prepared_iff_forall_iso (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    x ∈ (Submodule.span ℂ (Set.range (fun f : bordisms.Hom bordisms.empty A =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure ↔
    ∀ e : 𝒵₁.Iso 𝒵₁, e.val A x = x :=
  𝒵₁.prepared_iff_forall_iso Y.laws.toGluingIdentities boundaryGeometry.twistLaws A x

/-- 𝒯̂ on each actual boundary, covariant for the given conjugation. -/
def 𝒯 (Y : Diagrams boundaryGeometry) (A : Obj) : 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace
    (bordisms.bar A) :=
  𝒵₁.𝒯 Y.laws.toGluingIdentities boundaryGeometry.twistLaws A

theorem 𝒯_natural {A C : Obj} (f : bordisms.Hom A C) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (conjugation.conj f) (Y.𝒯 𝒵₁ A x) = Y.𝒯 𝒵₁ C (𝒵₁.evolution.op f x) :=
  𝒵₁.𝒯_natural Y.laws.toGluingIdentities boundaryGeometry.twistLaws f x

theorem 𝒯_involutive (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.map (boundaryOps.double A)).symm (Y.𝒯 𝒵₁ (bordisms.bar A) (Y.𝒯 𝒵₁ A x)) = x :=
  𝒵₁.𝒯_involutive Y.laws.toGluingIdentities boundaryGeometry.twistLaws A x

theorem iso_𝒯 (e : 𝒵₁.Iso 𝒵₂) (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    e.val (bordisms.bar A) (Y.𝒯 𝒵₁ A x) = Y.𝒯 𝒵₂ A (e.val A x) :=
  𝒵₁.iso_𝒯 𝒵₂ Y.laws.toGluingIdentities boundaryGeometry.twistLaws e A x

end Diagrams
end Bordisms
end Wormholes
