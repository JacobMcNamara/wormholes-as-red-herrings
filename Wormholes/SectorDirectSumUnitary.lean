module
public import Wormholes.EuclideanEvolutionEquivalence

/-!
# From a family g_μ to unitaries on the extended Hilbert spaces

Start with arbitrary unitaries g_μ ∶ 𝒵₁(μ) → 𝒵₂(μ). On ℋ̃_B
the corresponding unitary acts on the summand ℋ_B^μ ⊗ 𝒵₁(μ)
in (9.10) by id ⊗ g_μ. We construct it on the dense set of vectors
𝒵₁(f)x, f ∶ μ → B, and prove naturality for all morphisms in
𝒞_BU^vN. The unit and tensorator equations are imposed separately.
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
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


/-- The family of unitaries on the fibers 𝒵₁(μ) → 𝒵₂(μ). -/
abbrev UnitariesOnImages := ∀ i, imageHilbert K (sectors.rep i) ≃ₗᵢ[ℂ] imageHilbert J (sectors.rep i)

def chooseUnitaries : UnitariesOnImages K J sectors := fun i => compareSector K J (sectors.minimal i)

variable (g : UnitariesOnImages K J sectors)

/-- The unitary on ℋ̃_A given in (9.10) by ⨁_μ id ⊗ g_μ. -/
def directSumUnitary (A : Obj) : evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A :=
  Classical.choose (sector_unitary_of_dense K J sectors.rep g sectors.minimal sectors.separate A
    (imageVector_dense K sectors A) (imageVector_dense J sectors A))

theorem directSumUnitary_imageVector (A : Obj) (v : ImageVectorData K sectors.rep A) :
    directSumUnitary K J sectors g A (imageVector K sectors.rep A v) =
      imageVector J sectors.rep A (mapImageVectorData K J sectors.rep g A v) :=
  Classical.choose_spec (sector_unitary_of_dense K J sectors.rep g sectors.minimal sectors.separate A
    (imageVector_dense K sectors A) (imageVector_dense J sectors A)) v

theorem directSumUnitary_lift {A B : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (x : evolution₁.stateSpace A) :
    directSumUnitary K J sectors g B (lift K hT x) = lift J hT (directSumUnitary K J sectors g A x) :=
  sector_unitary_intertwines K J sectors.rep g (directSumUnitary K J sectors g)
    (directSumUnitary_imageVector K J sectors g) (imageVector_dense K sectors) hT x

theorem directSumUnitary_natural (A B : Obj) (f : bordisms.Hom A B) (x : evolution₁.stateSpace A) :
    directSumUnitary K J sectors g B (evolution₁.op f x) = evolution₂.op f (directSumUnitary K J sectors g
      A x) := by
  simpa only [lift_bordism] using directSumUnitary_lift K J sectors g (regularL_inBicommutant partitionFunction
    traceFolds (bordisms.ket partitionFunction f)) x

theorem imageVector_of_fixed (A : Obj) (leftFamily₂ : bordisms.LeftFamily partitionFunction A A)
    (hp : MinimalProjector partitionFunction traceFolds leftFamily₂) (x : evolution₁.stateSpace A)
      (hx : lift K hp.1.mem x = x) :
    ∃ v : ImageVectorData K sectors.rep A, imageVector K sectors.rep A v = x := by
  let X : ProjectorImage bordisms partitionFunction traceFolds := ⟨A, leftFamily₂, hp.1⟩
  let v : imageHilbert K X := ⟨x, (mem_projSpace _ _).mpr hx⟩
  obtain ⟨i, e, _⟩ := sectors.covers X hp
  obtain ⟨y, hy⟩ := imageAction_surjective K e v
  refine ⟨⟨i, e.hom ≫ imageι partitionFunction traceFolds X, y⟩, ?_⟩
  change imageOfIdentityUnitary traceFolds K X.obj
    (imageAction K (e.hom ≫ imageι partitionFunction traceFolds X) y) = x
  rw [imageAction_comp, ContinuousLinearMap.comp_apply, hy, imageOfIdentityUnitary_ι]
  rfl

theorem directSumUnitary_local (A : Obj) (leftFamily₂ : bordisms.LeftFamily partitionFunction A A)
    (hp : MinimalProjector partitionFunction traceFolds leftFamily₂) (x : evolution₁.stateSpace A)
      (hx : lift K hp.1.mem x = x) :
    ∃ i, ∀ g g' : UnitariesOnImages K J sectors, g i = g' i →
      directSumUnitary K J sectors g A x = directSumUnitary K J sectors g' A x := by
  obtain ⟨v, rfl⟩ := imageVector_of_fixed K sectors A leftFamily₂ hp x hx
  refine ⟨v.1, fun g g' h => ?_⟩
  rw [directSumUnitary_imageVector, directSumUnitary_imageVector]
  exact congrArg (imageVector J sectors.rep A)
    (show (⟨v.1, v.2.1, g v.1 v.2.2⟩ : ImageVectorData J sectors.rep A) =
      ⟨v.1, v.2.1, g' v.1 v.2.2⟩ by rw [h])

end Wormholes.TracePairingData.EuclideanEvolution
