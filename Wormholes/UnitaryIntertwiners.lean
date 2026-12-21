module

public import Wormholes.EuclideanEvolutionSymmetry

/-!
# Unitary intertwiners of Euclidean evolution

For a unitary intertwiner we require naturality for all bordisms and
preservation of 1 ∈ ℂ under (4.9). For two realizations it then preserves
fermion parity (`comparison_even`). Tensor compatibility is a further
condition. In particular the compact group of unitary intertwiners of
a theory with itself used here can be larger than G in (9.13).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h k

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}

/-- The equations for the unit at ∅ and for every Euclidean evolution operator. -/
def bordismConstraints (evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders) :
    evolution₁.SymmetryConstraints where
  ExtraOperatorIndex _ _ := Empty
  extraOp := Empty.elim
  Tensor := Empty
  left := Empty.elim
  right := Empty.elim
  output := Empty.elim
  tensor := fun j => nomatch j
  continuous_tensor := fun j => nomatch j

/-- The unitaries fix 1 ∈ ℂ under (4.9) and intertwine the operators
of all bordisms. -/
theorem bordismConstraints_iff (evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (u : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₁.stateSpace A) :
    (evolution₁.symmetrySystem evolution₁.bordismConstraints).Compatible u ↔
      u spatial.empty evolution₁.one = evolution₁.one ∧
      ∀ A B (f : bordisms.Hom A B) (x : evolution₁.stateSpace A), u B (evolution₁.op f x) =
        evolution₁.op f (u A x) := by
  constructor
  · intro h
    exact ⟨h.1, fun A B f x => h.2.1 A B (Sum.inl f) x⟩
  · rintro ⟨hv, hn⟩
    refine ⟨hv, ?_, ?_⟩
    · intro A B f x
      cases f with
      | inl f => exact hn A B f x
      | inr e => exact Empty.elim e
    · intro e
      exact Empty.elim e

/-- A family of unitaries intertwining the operators of all bordisms
and sending 1 to 1 at ∅ under (4.9). Compatibility with the tensor
product is imposed separately. -/
@[ext]
structure UnitaryIntertwiner (evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (evolution₂ : EuclideanEvolution.{k} spatial partitionFunction cylinders) where
  app : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A
  preservesUnit : app spatial.empty evolution₁.one = evolution₂.one
  natural : ∀ A B (f : bordisms.Hom A B) (x : evolution₁.stateSpace A), app B (evolution₁.op f x) =
    evolution₂.op f (app A x)

namespace UnitaryIntertwiner

variable {evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders} {evolution₂ :
  EuclideanEvolution.{k} spatial partitionFunction cylinders}
  (u : UnitaryIntertwiner evolution₁ evolution₂)

/-- Precompose by a unitary intertwiner from the first theory to itself. -/
def translate (g : evolution₁.SymmetryGroup evolution₁.bordismConstraints) : UnitaryIntertwiner evolution₁
    evolution₂ where
  app A := ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator g A).trans (u.app A)
  preservesUnit := by
    change u.app spatial.empty ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator g
      spatial.empty evolution₁.one) = evolution₂.one
    have hg : (evolution₁.symmetrySystem evolution₁.bordismConstraints).operator g spatial.empty
      evolution₁.one = evolution₁.one :=
      ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator_compatible g).1
    rw [hg, u.preservesUnit]
  natural := by
    intro A B f x
    change u.app B ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator g B (evolution₁.op f x)) =
      evolution₂.op f (u.app A ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator g A x))
    rw [((evolution₁.bordismConstraints_iff _).mp
      ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator_compatible g)).2 A B f x, u.natural]

@[simp]
theorem translate_apply (g : evolution₁.SymmetryGroup evolution₁.bordismConstraints) (A : Obj)
    (x : evolution₁.stateSpace A) :
    (u.translate g).app A x = u.app A ((evolution₁.symmetrySystem evolution₁.bordismConstraints).operator g
      A x) := rfl

/-- Every comparison is obtained by translating any fixed comparison. -/
theorem translate_surjective : Function.Surjective u.translate := by
  intro v
  let a (A : Obj) : evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₁.stateSpace A := (v.app A).trans (u.app A).symm
  have ha : (evolution₁.symmetrySystem evolution₁.bordismConstraints).Compatible a := by
    apply (evolution₁.bordismConstraints_iff a).mpr
    constructor
    · apply (u.app spatial.empty).injective
      change u.app spatial.empty ((u.app spatial.empty).symm (v.app spatial.empty evolution₁.one)) =
        u.app spatial.empty evolution₁.one
      rw [LinearIsometryEquiv.apply_symm_apply, v.preservesUnit, u.preservesUnit]
    · intro A B f x
      apply (u.app B).injective
      change u.app B ((u.app B).symm (v.app B (evolution₁.op f x))) =
        u.app B (evolution₁.op f ((u.app A).symm (v.app A x)))
      rw [LinearIsometryEquiv.apply_symm_apply, v.natural, u.natural,
        LinearIsometryEquiv.apply_symm_apply]
  refine ⟨⟨a, ha⟩, ?_⟩
  apply UnitaryIntertwiner.ext
  funext A
  apply LinearIsometryEquiv.ext
  intro x
  change u.app A ((u.app A).symm (v.app A x)) = v.app A x
  exact (u.app A).apply_symm_apply _

/-- Evaluation of translated comparisons is continuous in the strong topology. -/
theorem continuous_translate (A : Obj) (x : evolution₁.stateSpace A) :
    Continuous (fun g : evolution₁.SymmetryGroup evolution₁.bordismConstraints => (u.translate g).app A x) :=
  (u.app A).continuous.comp ((evolution₁.symmetrySystem
    evolution₁.bordismConstraints).continuous_operator_apply A x)

end UnitaryIntertwiner
end Wormholes.TracePairingData.EuclideanEvolution
