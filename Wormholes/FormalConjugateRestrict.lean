module

public import Wormholes.FormalConjugateTheory

/-!
# Restriction from formal conjugates to direct labels
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a h

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- Closed amplitudes are unchanged. Reflection positivity can be tested
on direct labels since every formal conjugate also has a direct view. -/
def partitionEquiv (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) :
    PartitionFunction bordisms.reflection ≃ PartitionFunction (source boundaryGeometry).reflection where
  toFun := partition boundaryGeometry
  invFun Z := {
    ζ := Z.ζ
    continuous_ζ := Z.continuous_ζ
    reflectionPositive A := Z.reflectionPositive (direct A) }
  left_inv _ := rfl
  right_inv _ := rfl

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction :
  PartitionFunction bordisms.reflection}

/-- Evaluate a theory on direct labels, including their original Hilbert
spaces, tensor unitaries and boundary maps. -/
def restrict (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction)) :
    FunctorialQFT.{h} boundaryOps partitionFunction where
  evolution := {
    stateSpace A := 𝒵₁.evolution.stateSpace (direct A)
    normed A := 𝒵₁.evolution.normed (direct A)
    innerSpace A := 𝒵₁.evolution.innerSpace (direct A)
    complete A := 𝒵₁.evolution.complete (direct A)
    emptyUnitary := 𝒵₁.evolution.emptyUnitary
    op {A C} := 𝒵₁.evolution.op (A := direct A) (B := direct C)
    comp {A C D} := 𝒵₁.evolution.comp (A := direct A) (B := direct C) (C := direct D)
    adjoint {A C} := 𝒵₁.evolution.adjoint (A := direct A) (B := direct C)
    scalar := 𝒵₁.evolution.scalar
    nondegenerate A := 𝒵₁.evolution.nondegenerate (direct A) }
  grade A := 𝒵₁.grade (direct A)
  tensor A C := 𝒵₁.tensor (direct A) (direct C)
  even_unit := 𝒵₁.even_unit
  even_op {A C} := 𝒵₁.even_op (A := direct A) (B := direct C)
  even_tensor A C := 𝒵₁.even_tensor (direct A) (direct C)
  tensor_naturality {A C D F} := 𝒵₁.tensor_naturality
    (A := direct A) (B := direct C) (C := direct D) (E := direct F)
  map {A C} := 𝒵₁.map (A := direct A) (B := direct C)
  post {A C D} := 𝒵₁.post (A := direct A) (B := direct C) (C := direct D)
  ident A := 𝒵₁.ident (direct A)
  comp {A C D} := 𝒵₁.comp (A := direct A) (B := direct C) (C := direct D)
  pair {A C D F} := 𝒵₁.pair (A := direct A) (B := direct C) (C := direct D) (E := direct F)
  unitL A := 𝒵₁.unitL (direct A)
  unitR A := 𝒵₁.unitR (direct A)
  assoc A C D := 𝒵₁.assoc (direct A) (direct C) (direct D)
  reassoc A C D := 𝒵₁.reassoc (direct A) (direct C) (direct D)
  swap A C := 𝒵₁.swap (direct A) (direct C)

theorem restrict_lift (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction) : restrict conjugation₂
    (lift conjugation₂ 𝒵₂) = 𝒵₂ := rfl

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
