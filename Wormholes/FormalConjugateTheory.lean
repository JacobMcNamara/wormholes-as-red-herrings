module

public import Wormholes.FormalConjugateBordisms
public import Wormholes.FormalConjugateAntiunitarySquare

/-!
# Lifting a functor to the presentation by formal conjugates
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

def ops (conjugation₂ : ConjugationConvention boundaryGeometry) :
    BoundaryOps ((collars boundaryGeometry).ketBordisms (thermal boundaryGeometry)
    (conjugation conjugation₂)) where
  Iso X Y := boundaryOps.Iso (underlying bordisms X) (underlying bordisms Y)
  post := boundaryOps.post
  ident X := boundaryOps.ident (underlying bordisms X)
  comp := boundaryOps.comp
  pair := boundaryOps.pair
  unitL X := boundaryOps.unitL (underlying bordisms X)
  unitR X := boundaryOps.unitR (underlying bordisms X)
  assoc X Y D := boundaryOps.assoc (underlying bordisms X) (underlying bordisms Y) (underlying bordisms D)
  reassoc X Y D := boundaryOps.reassoc (underlying bordisms X) (underlying bordisms Y) (underlying bordisms D)
  swap X Y := boundaryOps.swap (underlying bordisms X) (underlying bordisms Y)
  twist X := boundaryOps.twist (underlying bordisms X)
  double X := equalityIso (boundaryOps := boundaryOps) (congrArg (underlying bordisms) (bar_sq X).symm)

theorem ops_double (X : FormalBoundary Obj) :
    (ops conjugation₂).double X = equalityIso (boundaryOps := ops conjugation₂)
      (bar_sq X).symm := by cases X <;> rfl

def partition (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) (partitionFunction :
    PartitionFunction bordisms.reflection) :
    PartitionFunction (source boundaryGeometry).reflection where
  ζ := partitionFunction.ζ
  continuous_ζ := partitionFunction.continuous_ζ
  reflectionPositive X := partitionFunction.reflectionPositive (underlying bordisms X)

def evolution (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) (𝒵₂ : FunctorialQFT.{h} boundaryOps
    partitionFunction) :
    EuclideanEvolution (source boundaryGeometry).spatial (partition boundaryGeometry partitionFunction)
      ((collars boundaryGeometry).collars (thermal boundaryGeometry)) where
  stateSpace X := 𝒵₂.evolution.stateSpace (underlying bordisms X)
  normed X := 𝒵₂.evolution.normed (underlying bordisms X)
  innerSpace X := 𝒵₂.evolution.innerSpace (underlying bordisms X)
  complete X := 𝒵₂.evolution.complete (underlying bordisms X)
  emptyUnitary := 𝒵₂.evolution.emptyUnitary
  op := 𝒵₂.evolution.op
  comp := 𝒵₂.evolution.comp
  adjoint := 𝒵₂.evolution.adjoint
  scalar := 𝒵₂.evolution.scalar
  nondegenerate X := 𝒵₂.evolution.nondegenerate (underlying bordisms X)

/-- Keep the full Hilbert tensor functor, evaluating each displayed
boundary at its underlying boundary and each arrow at itself. -/
def lift : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction) where
  evolution := evolution boundaryGeometry 𝒵₂
  grade X := 𝒵₂.grade (underlying bordisms X)
  tensor X Y := 𝒵₂.tensor (underlying bordisms X) (underlying bordisms Y)
  even_unit := 𝒵₂.even_unit
  even_op := 𝒵₂.even_op
  even_tensor X Y := 𝒵₂.even_tensor (underlying bordisms X) (underlying bordisms Y)
  tensor_naturality := 𝒵₂.tensor_naturality
  map := 𝒵₂.map
  post := 𝒵₂.post
  ident X := 𝒵₂.ident (underlying bordisms X)
  comp := 𝒵₂.comp
  pair := 𝒵₂.pair
  unitL X := 𝒵₂.unitL (underlying bordisms X)
  unitR X := 𝒵₂.unitR (underlying bordisms X)
  assoc X Y D := 𝒵₂.assoc (underlying bordisms X) (underlying bordisms Y) (underlying bordisms D)
  reassoc X Y D := 𝒵₂.reassoc (underlying bordisms X) (underlying bordisms Y) (underlying bordisms D)
  swap X Y := 𝒵₂.swap (underlying bordisms X) (underlying bordisms Y)

theorem spin (X : FormalBoundary Obj) (x : (lift conjugation₂ 𝒵₂).evolution.stateSpace X) :
    (lift conjugation₂ 𝒵₂).map ((ops conjugation₂).twist X) x = ((lift conjugation₂ 𝒵₂).grade X).parity x :=
  𝒵₂.spin_statistics conjugation₂.diagrams.laws.toGluingIdentities boundaryGeometry.twistLaws
    (underlying bordisms X) x

/-- Existence on formal conjugates, separately from the question of
choosing a strict convention on a fixed collection of geometric objects. -/
theorem existence (conjugation₂ : ConjugationConvention boundaryGeometry) (partitionFunction :
    PartitionFunction bordisms.reflection) :
    ∃ (𝒵₁ : FunctorialQFT.{max v r} (ops conjugation₂) (partition boundaryGeometry partitionFunction))
      (U : ∀ X : FormalBoundary Obj, 𝒵₁.evolution.stateSpace X ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace X.bar),
      (∀ {X Y} (f : (source boundaryGeometry).Hom X Y) (x : 𝒵₁.evolution.stateSpace X),
        𝒵₁.evolution.op ((conjugation conjugation₂).conj f) (U X x) = U Y (𝒵₁.evolution.op f x)) ∧
      (∀ X (x : 𝒵₁.evolution.stateSpace X), U X.bar (U X x) = ((bar_sq X).symm ▸ x :
        𝒵₁.evolution.stateSpace X.bar.bar)) ∧
      ∀ X (x : 𝒵₁.evolution.stateSpace X), 𝒵₁.map ((ops conjugation₂).twist X) x = (𝒵₁.grade X).parity x := by
  obtain ⟨𝒵₁⟩ := conjugation₂.diagrams.existence partitionFunction
  refine ⟨lift conjugation₂ 𝒵₁, lifted𝒯 conjugation₂ 𝒵₁, fun {X Y} => natural conjugation₂ 𝒵₁ (X := X)
    (Y := Y), ?_, spin conjugation₂ 𝒵₁⟩
  intro X x
  cases X <;> exact square conjugation₂ 𝒵₁ _ x

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
