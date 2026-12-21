module
public import Wormholes.QFTWithCylinderIdentities
public import Wormholes.ConjugateArrows
public import Wormholes.DoubleConjugation

/-!
# Theorem 1.1 in terms of the operators of bordisms

`AnalyticData` collects geometric identities for cylinders,
conjugation, the trace pairing and partial composition. A
`Realization` assigns Hilbert spaces and operators with the given
partition function ζ. It writes the tensor product on pairs of
vectors and uses the equations on C_B(β) for β > 0.

For the data obtained from the gluing and symmetry identities,
`SymmetricLaws.analytic_existence` in SourceReconstruction proves
(a). For any such analytic data, `AnalyticData.uniqueness` in
SliceReconstruction proves (b) and `AnalyticData.invariance` in
InvariantStates proves (c).
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

/-- Geometric operations used by the analytic development. -/
structure AnalyticData (kets : KetBordisms spatial disjointUnion cylinders) where
  collars : CylindersWithIsomorphisms kets
  conjugate : kets.ConjugateData
  twice : kets.DoubleData
  traceFolds : bordisms.TraceFolds
  partialComposition : disjointUnion.PartialComposition
  gluing : partialComposition.Gluing

/-- The exchange formula is tested on homogeneous vectors of the same
parity. This includes a pair of odd vectors. `BoundaryAnalytic`
derives the formula for the operators of a functorial QFT. -/
structure Realization (identities : AnalyticData kets) (partitionFunction : PartitionFunction reflection)
    extends QFTWithCylinderIdentities.{h} identities.collars partitionFunction where
  exchange : identities.twice.ExchangeLaw evolution gradedTensor

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)

/-- Naturality of 𝒯̂ with respect to every bordism A → B. -/
theorem 𝒯_natural {A B : Obj} (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (identities.conjugate.conj f) (𝒵₁.𝒯 A x) = 𝒵₁.𝒯 B (𝒵₁.evolution.op f x) :=
  identities.conjugate.antiunitary_natural 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization 𝒵₁.snake f x

/-- On the image of Ĉ_A(t), applying 𝒯̂ twice gives the operator for
the same cylinder with outgoing boundary identified with Ā̄. -/
theorem 𝒯_square_cylinder (A : Obj) (t : ℝ) (ht : 0 < t) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (identities.twice.double A t) x =
      𝒵₁.𝒯 (kets.bar A) (𝒵₁.𝒯 A (𝒵₁.evolution.op (cylinders.cyl A t) x)) :=
  identities.twice.double_conjugation 𝒵₁.evolution 𝒵₁.gradedTensor 𝒵₁.snake 𝒵₁.exchange A t ht x

/-- The action of a morphism of the von Neumann completion on the QFT Hilbert spaces. -/
def extended {A B : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction identities.traceFolds leftFamily₁) :=
  EuclideanEvolution.lift 𝒵₁.presentation hT

theorem tensor {A B C E : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A B} {leftFamily₂ :
    bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction identities.traceFolds leftFamily₁)
      (hW : InBicommutant partitionFunction identities.traceFolds leftFamily₂)
    (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace C) :
    𝒵₁.extended (identities.partialComposition.product_inBicommutant partitionFunction identities.traceFolds
      cylinders identities.gluing hT hW)
      (𝒵₁.gradedTensor.pure A C x y) =
      𝒵₁.gradedTensor.pure B E (𝒵₁.extended hT x) (𝒵₁.extended hW y) :=
  𝒵₁.gradedTensor.toFactorization.lift_product identities.partialComposition identities.gluing
    identities.traceFolds 𝒵₁.presentation hT hW x y

/-- Naturality for all bordisms is equivalent to naturality for
the morphisms of the von Neumann completion (§7.3). -/
theorem natural_iff (η : ∀ B, 𝒵₁.evolution.stateSpace B →L[ℂ] 𝒵₂.evolution.stateSpace B) :
    (∀ A B (f : bordisms.Hom A B), (η B).comp (𝒵₁.evolution.op f) = (𝒵₂.evolution.op f).comp (η A)) ↔
    (∀ A B (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (hT : InBicommutant partitionFunction
      identities.traceFolds leftFamily₁),
      (η B).comp (𝒵₁.extended hT) = (𝒵₂.extended hT).comp (η A)) :=
  EuclideanEvolution.op_natural_iff_lift_natural 𝒵₁.presentation 𝒵₂.presentation η identities.traceFolds

/-- Statement of the compactness and invariant-state conclusion for a
particular realization. -/
def InvariantStates : Prop :=
  CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
    ∀ B, preparedSubspace (𝒵₁.evolution.prepare B) = fixedSubspace (𝒵₁.action B)

/-- Part (c) is equivalent to fullness for morphisms out of ∅. -/
theorem invariantStates_iff :
    𝒵₁.InvariantStates ↔ ∀ B, 𝒵₁.UnitFull identities.traceFolds B := by
  constructor
  · rintro ⟨_, _, _, h⟩ B
    exact (𝒵₁.fixed_iff_full identities.traceFolds B).mp (h B)
  · intro h
    exact ⟨𝒵₁.compact_aut, 𝒵₁.hausdorff_aut, 𝒵₁.topological_group_aut,
      fun B => (𝒵₁.fixed_iff_full identities.traceFolds B).mpr (h B)⟩

end Realization

namespace AnalyticData
variable (identities : AnalyticData kets) (partitionFunction : PartitionFunction reflection)

/-- Existence of a QFT in this presentation. -/
def Existence : Prop := Nonempty (Realization.{h} identities partitionFunction)

/-- Any two such QFTs are unitarily isomorphic. -/
def Uniqueness : Prop :=
  ∀ (𝒵₁ : Realization.{h} identities partitionFunction) (𝒵₂ : Realization.{h'} identities partitionFunction),
    Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities)

/-- For each such QFT, compactness of G and ℋ_B = ℋ̃_B^G for every B. -/
def Invariance : Prop := ∀ 𝒵₁ : Realization.{h} identities partitionFunction, 𝒵₁.InvariantStates

end AnalyticData
end Wormholes.TracePairingData
