module

public import Wormholes.SpinStatistics
public import Wormholes.SourcePresentation

/-!
# Unitary isomorphisms and the group G in Theorem 1.1(b)–(c)

A unitary monoidal natural isomorphism intertwines all bordism
operators and unitary isomorphisms of spatial manifolds and
preserves the grading. The proof uses spin–statistics to identify
the action of θ_B with (−1)^F, then applies uniqueness. The
existence of an isomorphism leaves room for the full group G
of unitary monoidal natural automorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}

namespace QFTWithBilinearTensorMap

variable (𝒵₁ : QFTWithBilinearTensorMap.{h} boundaryOps partitionFunction)
  (𝒵₂ : QFTWithBilinearTensorMap.{h'} boundaryOps partitionFunction)
  (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws)

/-- An even unitary monoidal natural isomorphism on all the given objects. -/
structure Preserves (u : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₂.evolution.stateSpace A) : Prop where
  preservesUnit : u spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one
  natural : ∀ A B (f : bordisms.Hom A B) x, u B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (u A x)
  boundary : ∀ A B (v : boundaryOps.Iso A B) x, u B (𝒵₁.map v x) = 𝒵₂.map v (u A x)
  even : ∀ A x, u A ((𝒵₁.gradedTensor.grade A).parity x) = (𝒵₂.gradedTensor.grade A).parity (u A x)
  tensor : ∀ A B x y, u (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) = 𝒵₂.gradedTensor.pure A B
    (u A x) (u B y)

abbrev Iso := {u : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₂.evolution.stateSpace A // 𝒵₁.Preserves 𝒵₂ u}

abbrev Aut := 𝒵₁.evolution.SymmetryGroup 𝒵₁.gradedTensor.constraints

abbrev action (B : Obj) := 𝒵₁.evolution.symmetryAction 𝒵₁.gradedTensor.constraints B

include L twistLaws

theorem uniqueness : Nonempty (𝒵₁.Iso 𝒵₂) := by
  obtain ⟨e⟩ := L.uniqueness (𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws)
    (𝒵₂.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws)
  exact ⟨⟨e.val, e.property.preservesUnit, e.property.natural, e.property.boundary,
    e.property.even, e.property.tensor⟩⟩

theorem compatible_iff (u : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.evolution.symmetrySystem 𝒵₁.gradedTensor.constraints).Compatible u ↔ 𝒵₁.Preserves 𝒵₁ u := by
  apply ((𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).compatible_iff u).trans
  exact ⟨fun e => ⟨e.preservesUnit,e.natural,e.boundary,e.even,e.tensor⟩,
    fun e => ⟨e.preservesUnit,e.natural,e.boundary,e.even,e.tensor⟩⟩

/-- Every automorphism is included, and all components are unchanged. -/
def autEquiv (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws) : 𝒵₁.Aut ≃ 𝒵₁.Iso 𝒵₁ where
  toFun g := ⟨g.val, (𝒵₁.compatible_iff L twistLaws _).mp g.property⟩
  invFun e := ⟨e.val, (𝒵₁.compatible_iff L twistLaws _).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem autEquiv_apply (g : 𝒵₁.Aut) (B : Obj) (x : 𝒵₁.evolution.stateSpace B) :
    (𝒵₁.autEquiv L twistLaws g).val B x = 𝒵₁.action B g x := rfl

theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action B) :=
  L.invariance (𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws)

theorem prepared_iff_forall_iso (B : Obj) (x : 𝒵₁.evolution.stateSpace B) :
    x ∈ (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure ↔
    ∀ e : 𝒵₁.Iso 𝒵₁, e.val B x = x := by
  rw [(𝒵₁.invariance L twistLaws).2.2.2 B, mem_fixedSubspace_iff]
  exact ⟨fun h e => h ((𝒵₁.autEquiv L twistLaws).symm e), fun h g => h (𝒵₁.autEquiv L twistLaws g)⟩

/-- The antiunitary 𝒯̂_A in (4.11), obtained as the strong limit of the
antilinear maps defined by the cylinder states |C_A(t)⟩ as t ↓ 0. -/
def 𝒯 (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws) (A : Obj) :
    𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (kets.bar A) :=
  ((𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).realization L.isomorphismsOnCylinders).𝒯 A

theorem 𝒯_natural {A B : Obj} (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (L.presentation.conjugate.conj f) (𝒵₁.𝒯 L twistLaws A x) = 𝒵₁.𝒯 L twistLaws B
      (𝒵₁.evolution.op f x) :=
  ((𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).realization
    L.isomorphismsOnCylinders).𝒯_natural f x

theorem 𝒯_square (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.𝒯 L twistLaws (kets.bar A) (𝒵₁.𝒯 L twistLaws A x) = 𝒵₁.map (boundaryOps.double A) x :=
  (𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).𝒯_square L.isomorphismsOnCylinders A x

theorem iso_𝒯 (e : 𝒵₁.Iso 𝒵₂) (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    e.val (kets.bar A) (𝒵₁.𝒯 L twistLaws A x) = 𝒵₂.𝒯 L twistLaws A (e.val A x) :=
  (𝒵₁.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws).iso_𝒯
    (𝒵₂.toQFTWithSpinStatistics L.isomorphismsOnCylinders twistLaws) L.isomorphismsOnCylinders
    ⟨e.val, e.property.preservesUnit, e.property.natural, e.property.boundary,
      e.property.even, e.property.tensor⟩ A x

end QFTWithBilinearTensorMap

end Wormholes.TracePairingData
