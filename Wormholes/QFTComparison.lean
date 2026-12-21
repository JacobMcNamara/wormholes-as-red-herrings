module

public import Wormholes.FunctorialQFT
public import Wormholes.UnitaryComparison

/-!
# Full unitary isomorphisms and 𝒯̂ on the completed tensor formulation
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}

namespace FunctorialQFT

variable (𝒵₁ : FunctorialQFT.{h} boundaryOps partitionFunction) (𝒵₂ : FunctorialQFT.{h'} boundaryOps
  partitionFunction)
  (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws)

/-- All unitary families preserving 1 ∈ ℂ, bordisms, boundary
identifications, grading and tensor product. -/
abbrev Iso := 𝒵₁.toQFTWithBilinearTensorMap.Iso 𝒵₂.toQFTWithBilinearTensorMap

abbrev Aut := 𝒵₁.toQFTWithBilinearTensorMap.Aut

abbrev action (A : Obj) := 𝒵₁.toQFTWithBilinearTensorMap.action A

/-- Tensor compatibility is on the actual tensorators of both theories. -/
theorem iso_tensor (e : 𝒵₁.Iso 𝒵₂) (A B : Obj) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B) :
    e.val (disjointUnion.obj A B) (𝒵₁.tensor A B (HilbertTensor.pure x y)) =
      𝒵₂.tensor A B (HilbertTensor.pure (e.val A x) (e.val B y)) :=
  e.property.tensor A B x y

/-- The full group is used with its pointwise strong topology. -/
def autEquiv (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws) : 𝒵₁.Aut ≃ 𝒵₁.Iso 𝒵₁ :=
  𝒵₁.toQFTWithBilinearTensorMap.autEquiv L twistLaws

/-- Canonical antiunitary 𝒯̂ on the actual state spaces. -/
def 𝒯 (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws) (A : Obj) :
    𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (kets.bar A) :=
  𝒵₁.toQFTWithBilinearTensorMap.𝒯 L twistLaws A

include L twistLaws

theorem 𝒯_natural {A B : Obj} (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (L.glue.conj f) (𝒵₁.𝒯 L twistLaws A x) = 𝒵₁.𝒯 L twistLaws B (𝒵₁.evolution.op f x) :=
  𝒵₁.toQFTWithBilinearTensorMap.𝒯_natural L twistLaws f x

theorem 𝒯_square (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.𝒯 L twistLaws (kets.bar A) (𝒵₁.𝒯 L twistLaws A x) = 𝒵₁.map (boundaryOps.double A) x :=
  𝒵₁.toQFTWithBilinearTensorMap.𝒯_square L twistLaws A x

/-- Transport twice-conjugated vectors back by the specified identification. -/
theorem 𝒯_involutive (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.map (boundaryOps.double A)).symm (𝒵₁.𝒯 L twistLaws (kets.bar A) (𝒵₁.𝒯 L twistLaws A x)) = x := by
  rw [𝒵₁.𝒯_square L twistLaws, LinearIsometryEquiv.symm_apply_apply]

theorem iso_𝒯 (e : 𝒵₁.Iso 𝒵₂) (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    e.val (kets.bar A) (𝒵₁.𝒯 L twistLaws A x) = 𝒵₂.𝒯 L twistLaws A (e.val A x) :=
  𝒵₁.toQFTWithBilinearTensorMap.iso_𝒯 𝒵₂.toQFTWithBilinearTensorMap L twistLaws e A x

theorem spin_statistics (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.map (boundaryOps.twist A) x = (𝒵₁.grade A).parity x :=
  𝒵₁.toQFTWithBilinearTensorMap.spin_statistics L.isomorphismsOnCylinders twistLaws A x

theorem uniqueness : Nonempty (𝒵₁.Iso 𝒵₂) :=
  𝒵₁.toQFTWithBilinearTensorMap.uniqueness 𝒵₂.toQFTWithBilinearTensorMap L twistLaws

theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action B) :=
  𝒵₁.toQFTWithBilinearTensorMap.invariance L twistLaws

theorem prepared_iff_forall_iso (B : Obj) (x : 𝒵₁.evolution.stateSpace B) :
    x ∈ (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure ↔
    ∀ e : 𝒵₁.Iso 𝒵₁, e.val B x = x :=
  𝒵₁.toQFTWithBilinearTensorMap.prepared_iff_forall_iso L twistLaws B x

end FunctorialQFT
end Wormholes.TracePairingData
