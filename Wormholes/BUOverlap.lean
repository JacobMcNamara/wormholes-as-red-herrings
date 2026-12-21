module

public import Wormholes.BUBridgeDensity
public import Wormholes.BUHalfERBridges
public import Wormholes.OrthogonalHilbertPairs

/-!
# The two-boundary Hilbert space as a sum over μ (7.58)

For x : μ ⟶ B and y : A ⟶ μ, the tensor x ⊗ y is sent to
|x ∘ y⟩ / √d_μ in 𝒞_BU^HS(A → B). These vectors have the tensor
product inner product for fixed μ. The images for different μ
are orthogonal, and together they span a dense subspace.
`overlapEquiv` gives the unitary from the Hilbert direct sum.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i j : sectors.Index} {A B C : Obj}

open scoped Classical

/-- The state of two half-ER bridges with matching μ in (7.58). -/
def pairHalfERBridges (A B : Obj) (i : sectors.Index) (x : HomFromSector.{w} sectors cylinders i B)
    (y : HomToSector.{w} sectors cylinders i A) :
    bordisms.HSHom partitionFunction A B :=
  normalizedBridge sectors cylinders (compressFromSector sectors cylinders x)
    (compressToSectorDagger sectors cylinders y)

theorem pairHalfERBridges_inner (A B : Obj) (i : sectors.Index)
    (x u : HomFromSector.{w} sectors cylinders i B) (y v : HomToSector.{w} sectors cylinders i A) :
    inner ℂ (pairHalfERBridges sectors cylinders A B i x y) (pairHalfERBridges sectors cylinders A B i u v) =
      inner ℂ x u * inner ℂ y v := by
  rw [pairHalfERBridges, pairHalfERBridges, normalizedBridge_gram, compressFromSector_inner,
    compressToSectorDagger_inner]

theorem pairHalfERBridges_orthogonal (A B : Obj) (i j : sectors.Index) (h : i ≠ j)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i A)
    (u : HomFromSector.{w} sectors cylinders j B) (v : HomToSector.{w} sectors cylinders j A) :
    inner ℂ (pairHalfERBridges sectors cylinders A B i x y) (pairHalfERBridges sectors cylinders A B j u v) =
      0 :=
  normalizedBridge_orthogonal sectors cylinders h _ _ _ _

theorem pairHalfERBridges_dense (A B : Obj) :
    (Submodule.span ℂ (Set.range (fun d : Σ i, HomFromSector.{w} sectors cylinders i B × HomToSector.{w}
      sectors cylinders i A =>
      pairHalfERBridges sectors cylinders A B d.1 d.2.1 d.2.2))).topologicalClosure = ⊤ := by
  apply normalizedBridge_dense sectors cylinders
  intro i f g
  obtain ⟨x, rfl⟩ := compressFromSector_surjective.{w} sectors cylinders i B f
  obtain ⟨y, rfl⟩ := compressToSectorDagger_surjective.{w} sectors cylinders i A g
  exact Submodule.subset_span ⟨⟨i, x, y⟩, rfl⟩

abbrev overlapSum (A B : Obj) :=
  lp (fun i => HilbertTensor (HomFromSector.{w} sectors cylinders i B) (HomToSector.{w} sectors cylinders i A)) 2

/-- The unitary ⨁_μ ⟨⟨μ|B⟩⟩ ⊗ ⟨⟨A|μ⟩⟩ ≃ 𝒞_BU^HS(A → B). -/
def overlapEquiv (A B : Obj) : overlapSum.{w} sectors cylinders A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction
    A B :=
  orthogonalHilbertPairs (fun i => HomFromSector.{w} sectors cylinders i B) (fun i =>
    HomToSector.{w} sectors cylinders i A)
    (pairHalfERBridges sectors cylinders A B) (pairHalfERBridges_inner sectors cylinders A B)
      (pairHalfERBridges_orthogonal sectors cylinders A B)
    (pairHalfERBridges_dense sectors cylinders A B)

@[simp] theorem overlapEquiv_pure (A B : Obj) (i : sectors.Index)
    (x : HomFromSector.{w} sectors cylinders i B) (y : HomToSector.{w} sectors cylinders i A) :
    overlapEquiv sectors cylinders A B (lp.single 2 i (HilbertTensor.pure x y)) =
      pairHalfERBridges sectors cylinders A B i x y :=
  orthogonalHilbertPairs_pure (fun k => HomFromSector.{w} sectors cylinders k B) (fun k =>
    HomToSector.{w} sectors cylinders k A)
    (pairHalfERBridges sectors cylinders A B) (pairHalfERBridges_inner sectors cylinders A B)
      (pairHalfERBridges_orthogonal sectors cylinders A B)
    (pairHalfERBridges_dense sectors cylinders A B) i x y

/-- Taking the adjoint exchanges the two factors and takes their adjoints. -/
theorem pairHalfERBridges_dagger (x : HomFromSector.{w} sectors cylinders i B)
    (y : HomToSector.{w} sectors cylinders i A) :
    bordisms.dagger partitionFunction (pairHalfERBridges sectors cylinders A B i x y) =
      pairHalfERBridges.{w} sectors cylinders B A i (dagger y) (dagger x) := by
  unfold pairHalfERBridges compressToSectorDagger
  erw [normalizedBridge_dagger, dagger_dagger x]

end Wormholes.TracePairingData.CBU
