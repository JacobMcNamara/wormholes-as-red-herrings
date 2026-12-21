module

public import Wormholes.BoundaryAnalytic
public import Wormholes.BoundaryNaturality
public import Wormholes.SliceReconstruction

/-!
# Uniqueness up to unitary isomorphism (Theorem 1.1(b))

The isomorphism constructed on the Hilbert spaces intertwines all
bordism operators. It also intertwines the action of each unitary
isomorphism u : B ⟶ B′ of spatial 𝓧-manifolds, by applying (4.8)
to the operators of u ∘ C_B(β). This gives the full automorphism
group when we compare a QFT with itself.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}


namespace QFTWithSpinStatistics

variable {boundaryOps : BoundaryOps kets} (𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)
  (𝒵₂ : QFTWithSpinStatistics.{h'} boundaryOps partitionFunction)
  {identities : AnalyticData kets} (hX : boundaryOps.IsomorphismsOnCylinders identities)

/-- The family preserves the unit and grading, respects tensor products
and is natural for all bordisms and all unitary isomorphisms of
spatial 𝓧-manifolds. -/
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

theorem compatible_iff (u : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.evolution.symmetrySystem 𝒵₁.gradedTensor.constraints).Compatible u ↔ 𝒵₁.Preserves 𝒵₁ u := by
  rw [𝒵₁.gradedTensor.compatible_iff]
  constructor
  · rintro ⟨hv, hn, he, ht⟩
    exact ⟨hv, hn, fun _ _ v x => 𝒵₁.comparison_map 𝒵₁ ⟨u, hv, hn⟩ v x, he, ht⟩
  · intro h
    exact ⟨h.preservesUnit, h.natural, h.even, h.tensor⟩

/-- The group used below consists of exactly the automorphisms of the
given boundary theory. The identification retains every component. -/
def autEquiv : 𝒵₁.Aut ≃ 𝒵₁.Iso 𝒵₁ where
  toFun g := ⟨g.val, (𝒵₁.compatible_iff _).mp g.property⟩
  invFun e := ⟨e.val, (𝒵₁.compatible_iff _).mpr e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem autEquiv_apply (g : 𝒵₁.Aut) (B : Obj) (x : 𝒵₁.evolution.stateSpace B) :
    (𝒵₁.autEquiv g).val B x = 𝒵₁.action B g x := rfl

/-- The proof uses the shared source presentation and the partition
function, and allows different universes for the state spaces. -/
theorem uniqueness (hX : boundaryOps.IsomorphismsOnCylinders identities) : Nonempty (𝒵₁.Iso 𝒵₂) := by
  obtain ⟨e⟩ := (𝒵₁.realization hX).monoidal_uniqueness (𝒵₂.realization hX)
  exact ⟨⟨e.app, e.preservesUnit, e.natural,
    fun _ _ v x => 𝒵₁.comparison_map 𝒵₂ ⟨e.app, e.preservesUnit, e.natural⟩ v x,
    e.even, e.tensor⟩⟩

/-- A unitary isomorphism of QFTs intertwines the antiunitaries 𝒯̂_A. -/
theorem iso_𝒯 (hX : boundaryOps.IsomorphismsOnCylinders identities) (e : 𝒵₁.Iso 𝒵₂) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    e.val (kets.bar A) ((𝒵₁.realization hX).𝒯 A x) =
      (𝒵₂.realization hX).𝒯 A (e.val A x) :=
  (𝒵₁.realization hX).toQFTWithCylinderIdentities.iso_𝒯 (𝒵₂.realization hX).toQFTWithCylinderIdentities
    ⟨e.val, e.property.preservesUnit, e.property.natural, e.property.even, e.property.tensor⟩ A x

end QFTWithSpinStatistics
end Wormholes.TracePairingData
