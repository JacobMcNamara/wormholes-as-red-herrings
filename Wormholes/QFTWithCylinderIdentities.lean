module
public import Wormholes.CylinderConjugation
public import Wormholes.UnitFullness
public import Wormholes.LiftTensor
public import Wormholes.ConjugationNaturality
public import Wormholes.PreparedEquivalence

/-!
# Equations for a unitary QFT tested on cylinders

`F.op` acts on every bordism. For the unitors, associativity,
symmetry and spin–statistics, use equations on bordisms obtained
by composing isomorphisms with cylinders C_B(β), β > 0. This
formulation makes sense in the non-unital bordism category of §3.2.
The strong limit in (4.8) recovers the equations on vectors.

Here we prove compactness of G and ℋ_B ⊆ ℋ̃_B^G. The converse
reduces to fullness on morphisms out of ∅ (`fixed_iff_full`).
`Realization.unitFull` proves this in InvariantStates.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

/-- Cylinders with the unitors, associator, symmetry and the two boundary
isomorphisms used in the contractions. In both orders the exchange of
the outer factors includes θ_{Ā} on the Ā in the pair A ⊔ Ā. -/
structure CylindersWithIsomorphisms (kets : KetBordisms spatial disjointUnion cylinders) where
  reversals : kets.CylinderReversals
  cylinderContractions : reversals.ContractionIdentities
  assoc : ∀ A B C, ℝ → bordisms.Hom (disjointUnion.obj (disjointUnion.obj A B) C)
    (disjointUnion.obj A (disjointUnion.obj B C))
  swap : ∀ A B, ℝ → bordisms.Hom (disjointUnion.obj A B) (disjointUnion.obj B A)

/-- The part of Definition 4.6 needed here, with the tensor equations
on pure tensors. `EuclideanEvolution` includes the identification ℋ̃_∅ ≃ ℂ in (4.9) and
non-degeneracy. The spin–statistics equation used here is proved in
`QFTWithBilinearTensorMap.spin_statistics` for the QFT of the theorem. -/
structure QFTWithCylinderIdentities (cylinderIsos : CylindersWithIsomorphisms kets) (partitionFunction :
    PartitionFunction reflection) where
  evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders
  gradedTensor : evolution.GradedFactorization disjointUnion
  unit : cylinderIsos.reversals.UnitLaw evolution gradedTensor.toFactorization
  twist : cylinderIsos.reversals.TwistLaw evolution gradedTensor
  associativity : ∀ A B C t, 0 < t → ∀ x y z,
    evolution.op (cylinderIsos.assoc A B C t) (gradedTensor.pure _ C (gradedTensor.pure A B x y) z) =
      gradedTensor.pure A _ (evolution.op (cylinders.cyl A t) x)
        (gradedTensor.pure B C (evolution.op (cylinders.cyl B t) y) (evolution.op (cylinders.cyl C t) z))
  symmetry : ∀ A B t, 0 < t → ∀ (p q : Bool) x y,
    (gradedTensor.grade A).Homogeneous p x → (gradedTensor.grade B).Homogeneous q y →
    evolution.op (cylinderIsos.swap A B t) (gradedTensor.pure A B x y) =
      (if p && q then (-1 : ℂ) else 1) •
        gradedTensor.pure B A (evolution.op (cylinders.cyl B t) y) (evolution.op (cylinders.cyl A t) x)

namespace QFTWithCylinderIdentities
variable {cylinderIsos : CylindersWithIsomorphisms kets} (𝒵₁ : QFTWithCylinderIdentities.{h} cylinderIsos
  partitionFunction) (𝒵₂ : QFTWithCylinderIdentities.{h'} cylinderIsos partitionFunction)

theorem snake : kets.Snake 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization :=
  cylinderIsos.reversals.snake 𝒵₁.evolution 𝒵₁.gradedTensor cylinderIsos.cylinderContractions 𝒵₁.unit 𝒵₁.twist

def presentation (A B : Obj) : 𝒵₁.evolution.HomKetData A B :=
  kets.realization 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization 𝒵₁.snake A B

/-- The antiunitary 𝒯̂_A of (4.11), constructed by contracting the cylinder
state |C_A(t)⟩ and taking t ↓ 0. It maps ℋ̃_A to ℋ̃_{Ā}. -/
def 𝒯 (A : Obj) : 𝒵₁.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace (kets.bar A) :=
  kets.antiunitary 𝒵₁.evolution 𝒵₁.gradedTensor.toFactorization 𝒵₁.snake A

/-- All unitary families respecting 1 ∈ ℂ, all bordisms, grading,
and all disjoint-union maps. The topology is pointwise strong. -/
abbrev Aut := 𝒵₁.evolution.SymmetryGroup 𝒵₁.gradedTensor.constraints

abbrev action (B : Obj) := 𝒵₁.evolution.symmetryAction 𝒵₁.gradedTensor.constraints B

theorem compact_op {A B : Obj} (f : bordisms.Hom A B) : IsCompactOperator (𝒵₁.evolution.op f) :=
  𝒵₁.evolution.op_compact_of_homKetData 𝒵₁.presentation f

theorem compact_aut : CompactSpace 𝒵₁.Aut :=
  𝒵₁.evolution.symmetryGroup_compactSpace 𝒵₁.gradedTensor.constraints 𝒵₁.presentation

theorem hausdorff_aut : T2Space 𝒵₁.Aut := inferInstance

theorem topological_group_aut : IsTopologicalGroup 𝒵₁.Aut := inferInstance

theorem symmetry_𝒯 (g : 𝒵₁.Aut) (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.action (kets.bar A) g (𝒵₁.𝒯 A x) = 𝒵₁.𝒯 A (𝒵₁.action A g x) :=
  kets.antiunitary_symmetry 𝒵₁.gradedTensor 𝒵₁.snake g A x

theorem prepared_le_fixed (B : Obj) :
    preparedSubspace (𝒵₁.evolution.prepare B) ≤ fixedSubspace (𝒵₁.action B) :=
  𝒵₁.evolution.preparedSubspace_le_symmetryFixed 𝒵₁.gradedTensor.constraints B

/-- Fullness on morphisms out of ∅. Every intertwiner ℋ̃_∅ → ℋ̃_B
for G comes from a morphism of the von Neumann completion. -/
def UnitFull (traceFolds : bordisms.TraceFolds) (B : Obj) : Prop :=
  ∀ W : 𝒵₁.evolution.stateSpace spatial.empty →L[ℂ] 𝒵₁.evolution.stateSpace B,
    (∀ g x, 𝒵₁.action B g (W x) = W (𝒵₁.action spatial.empty g x)) →
    ∃ leftFamily : bordisms.LeftFamily partitionFunction spatial.empty B, ∃ hT :
      InBicommutant partitionFunction traceFolds leftFamily,
      EuclideanEvolution.lift 𝒵₁.presentation hT = W

theorem fixed_iff_full (traceFolds : bordisms.TraceFolds) (B : Obj) :
    preparedSubspace (𝒵₁.evolution.prepare B) = fixedSubspace (𝒵₁.action B) ↔ 𝒵₁.UnitFull traceFolds B :=
  𝒵₁.evolution.prepared_eq_fixed_iff_unit_fullness 𝒵₁.gradedTensor.constraints traceFolds 𝒵₁.presentation B

/-- The unitary, even, monoidal natural isomorphisms between two
realizations. The two Hilbert space universes can be chosen independently. -/
structure Iso where
  app : ∀ A, 𝒵₁.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵₂.evolution.stateSpace A
  preservesUnit : app spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one
  natural : ∀ A B (f : bordisms.Hom A B) x, app B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (app A x)
  even : ∀ A x, app A ((𝒵₁.gradedTensor.grade A).parity x) = (𝒵₂.gradedTensor.grade A).parity (app A x)
  tensor : ∀ A B x y,
    app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) = 𝒵₂.gradedTensor.pure A B (app A x) (app B y)

theorem iso_𝒯 (e : 𝒵₁.Iso 𝒵₂) (A : Obj) (x : 𝒵₁.evolution.stateSpace A) :
    e.app (kets.bar A) (𝒵₁.𝒯 A x) = 𝒵₂.𝒯 A (e.app A x) :=
  kets.antiunitary_natural 𝒵₁.evolution 𝒵₂.evolution 𝒵₁.gradedTensor.toFactorization
    𝒵₂.gradedTensor.toFactorization
    e.app (fun {_ _} => e.natural _ _) e.preservesUnit e.tensor 𝒵₁.snake 𝒵₂.snake A x

theorem iso_prepares (e : 𝒵₁.Iso 𝒵₂) (B : Obj) (x : reflection.Filling B) :
    e.app B (𝒵₁.evolution.prepare B x) = 𝒵₂.evolution.prepare B x := by
  unfold EuclideanEvolution.prepare
  rw [e.natural, e.preservesUnit]

end QFTWithCylinderIdentities
end Wormholes.TracePairingData
