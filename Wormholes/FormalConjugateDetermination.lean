module

public import Wormholes.FormalConjugateCanonical

/-!
# Positive cylinders determine 𝒯̂ on formal boundaries
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace ConjugationConvention.FormalBoundary

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection} (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction)
    {X Y D : FormalBoundary Obj}

open Filter Topology
variable (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction))

theorem canonical_coefficient (X : FormalBoundary Obj) (t : ℝ) (ht' : 0 < t)
    (x : 𝒵₁.evolution.stateSpace X) (y : 𝒵₁.evolution.stateSpace X.bar) :
    inner ℂ y (canonical conjugation₂ 𝒵₁ X (𝒵₁.evolution.op ((collars boundaryGeometry).cyl X t) x)) =
      inner ℂ (𝒵₁.tensor X X.bar (HilbertTensor.pure x y))
        (𝒵₁.evolution.op ((source boundaryGeometry).ketBordism X X ((collars boundaryGeometry).cyl X t))
          𝒵₁.evolution.one) := by
  let e := forgetIso conjugation₂ 𝒵₁
  let V := lift conjugation₂ (restrict conjugation₂ 𝒵₁)
  let f := (collars boundaryGeometry).cyl X t
  let g := (source boundaryGeometry).ketBordism X X f
  have hy : e.val X.bar (canonical conjugation₂ 𝒵₁ X (𝒵₁.evolution.op f x)) =
      lifted𝒯 conjugation₂ (restrict conjugation₂ 𝒵₁) X (V.evolution.op f (e.val X x)) :=
    (canonical_forget conjugation₂ 𝒵₁ X _).trans
      (congrArg (lifted𝒯 conjugation₂ (restrict conjugation₂ 𝒵₁) X) (e.property.natural X X f x))
  have hv : e.val ((source boundaryGeometry).disj X X.bar) (𝒵₁.evolution.op g 𝒵₁.evolution.one) =
      V.evolution.op g V.evolution.one :=
    (e.property.natural _ _ g 𝒵₁.evolution.one).trans (congrArg (V.evolution.op g) e.property.preservesUnit)
  have hp := 𝒵₁.iso_tensor V e X X.bar x y
  erw [← (e.val X.bar).inner_map_map y, hy,
    ← (e.val ((source boundaryGeometry).disj X X.bar)).inner_map_map, hp,hv]
  exact coefficient conjugation₂ (restrict conjugation₂ 𝒵₁) X t ht' _ _

theorem determined (X : FormalBoundary Obj) (U : 𝒵₁.evolution.stateSpace X ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace X.bar)
    (hu : ∀ t : ℝ, 0 < t → ∀ (x : 𝒵₁.evolution.stateSpace X) (y : 𝒵₁.evolution.stateSpace X.bar),
      inner ℂ y (U (𝒵₁.evolution.op ((collars boundaryGeometry).cyl X t) x)) =
        inner ℂ (𝒵₁.tensor X X.bar (HilbertTensor.pure x y))
          (𝒵₁.evolution.op ((source boundaryGeometry).ketBordism X X ((collars boundaryGeometry).cyl X t))
            𝒵₁.evolution.one)) :
    canonical conjugation₂ 𝒵₁ X = U := by
  ext x
  apply tendsto_nhds_unique ((canonical conjugation₂ 𝒵₁ X).continuous.continuousAt.tendsto.comp
    (𝒵₁.evolution.nondegenerate X x))
  apply (U.continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate X x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  apply ext_inner_left ℂ
  intro y
  exact (hu t ht' x y).trans (canonical_coefficient conjugation₂ 𝒵₁ X t ht' x y).symm

/-- Any two proofs of the gluing identities give the same family
of antiunitaries. -/
theorem agrees (Y : Diagrams (geometry conjugation₂)) (X : FormalBoundary Obj) :
    canonical conjugation₂ 𝒵₁ X = Y.𝒯 𝒵₁ X := by
  apply determined conjugation₂ 𝒵₁ X
  intro t ht' x y
  let W := Y.laws.toGluingIdentities.isomorphismsOnCylinders
  let R := (𝒵₁.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics W
    (geometry conjugation₂).twistLaws).realization W
  let kets := (collars boundaryGeometry).ketBordisms (thermal boundaryGeometry) (conjugation conjugation₂)
  exact (congrArg (inner ℂ y) (kets.contraction_eq_antiunitary_cylinder R.evolution
    R.gradedTensor.toFactorization R.snake X ht' x).symm).trans
      (kets.inner_contraction R.evolution R.gradedTensor.toFactorization X t x y)

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
