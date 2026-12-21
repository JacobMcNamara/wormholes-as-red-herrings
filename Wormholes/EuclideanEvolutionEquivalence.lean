module
public import Wormholes.CompareSectors
public import Wormholes.SectorRepresentatives
public import Wormholes.SectorDensity

/-!
# Unitary equivalence of the Euclidean evolution operators

Given two families of Hilbert spaces and operators for the same ζ with the
ket identities in `HomKetData`, we construct unitaries intertwining N̂ for
every bordism N. They act on the full Hilbert spaces ℋ̃_B, even when the
states M̂(1) span only a proper subspace. Compatibility with the tensor
products in (4.9) is a further requirement in Theorem 1.1(b).
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData.EuclideanEvolution

universe h h' b b' e e'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders} {evolution₂ :
    EuclideanEvolution.{h'} spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
  (K : ∀ A B, HomKetData.{h,b,e} evolution₁ A B)
  (J : ∀ A B, HomKetData.{h',b',e'} evolution₂ A B)


theorem imageVector_dense (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (A : Obj) :
    (Submodule.span ℂ (Set.range (imageVector K sectors.rep A))).topologicalClosure = ⊤ := by
  apply dense_sector_vectors K traceFolds A _ (Submodule.isClosed_topologicalClosure _)
  intro p hp x hx
  let X : ProjectorImage bordisms partitionFunction traceFolds := ⟨A, p, hp.1⟩
  let v : imageHilbert K X := ⟨x, (mem_projSpace _ _).mpr hx⟩
  obtain ⟨i, e, _⟩ := sectors.covers X hp
  obtain ⟨y, hy⟩ := imageAction_surjective K e v
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨⟨i, e.hom ≫ imageι partitionFunction traceFolds X, y⟩, ?_⟩
  change imageOfIdentityUnitary traceFolds K X.obj
    (imageAction K (e.hom ≫ imageι partitionFunction traceFolds X) y) = x
  rw [imageAction_comp, ContinuousLinearMap.comp_apply, hy, imageOfIdentityUnitary_ι]
  rfl

/-- Unitary natural isomorphism at the regular double-commutant level.
There is no monoidal compatibility condition on the family u. -/
theorem exists_lift_equiv (traceFolds : bordisms.TraceFolds) :
    ∃ u : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A, ∀ A B (leftFamily :
      bordisms.LeftFamily partitionFunction A B) (hT : InBicommutant partitionFunction traceFolds leftFamily)
      (x : evolution₁.stateSpace A), u B (lift K hT x) = lift J hT (u A x) := by
  let M := sectorRepresentatives partitionFunction traceFolds cylinders
  let η := fun i => compareSector K J (M.minimal i)
  choose u hu using fun A => sector_unitary_of_dense K J M.rep η M.minimal M.separate A
    (imageVector_dense K M A) (imageVector_dense J M A)
  exact ⟨u, fun _ _ _ hT => sector_unitary_intertwines K J M.rep η u hu
    (imageVector_dense K M) hT⟩

include K J in
theorem exists_op_equiv (traceFolds : bordisms.TraceFolds) :
    ∃ u : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A, ∀ A B (f : bordisms.Hom A B)
      (x : evolution₁.stateSpace A),
      u B (evolution₁.op f x) = evolution₂.op f (u A x) := by
  obtain ⟨u, hu⟩ := exists_lift_equiv K J traceFolds
  refine ⟨u, fun A B f x => ?_⟩
  simpa only [lift_bordism] using
    hu A B (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f))
      (regularL_inBicommutant partitionFunction traceFolds (bordisms.ket partitionFunction f)) x

end Wormholes.TracePairingData.EuclideanEvolution
