module

public import Wormholes.FormalConjugateRestrict

/-!
# Unitary monoidal isomorphisms on formal conjugates
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a h h'

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)
    {partitionFunction : PartitionFunction bordisms.reflection}

/-- Lift each component at the underlying spatial manifold. -/
def liftIso {𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction} {𝒵₁ : FunctorialQFT.{h'} boundaryOps
    partitionFunction}
    (e : 𝒵₂.Iso 𝒵₁) : (lift conjugation₂ 𝒵₂).Iso (lift conjugation₂ 𝒵₁) :=
  ⟨fun X => e.val (underlying bordisms X), e.property.preservesUnit,
    fun X Y => e.property.natural (underlying bordisms X) (underlying bordisms Y),
    fun X Y => e.property.boundary (underlying bordisms X) (underlying bordisms Y),
    fun X => e.property.even (underlying bordisms X),
    fun X Y => e.property.tensor (underlying bordisms X) (underlying bordisms Y)⟩

/-- Restrict a unitary monoidal family to the objects `direct A`. -/
def restrictIso {𝒵₂ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction)}
    {𝒵₁ : FunctorialQFT.{h'} (ops conjugation₂) (partition boundaryGeometry partitionFunction)}
    (e : 𝒵₂.Iso 𝒵₁) : (restrict conjugation₂ 𝒵₂).Iso (restrict conjugation₂ 𝒵₁) :=
  ⟨fun A => e.val (direct A), e.property.preservesUnit,
    fun A C => e.property.natural (direct A) (direct C),
    fun A C => e.property.boundary (direct A) (direct C),
    fun A => e.property.even (direct A),
    fun A C => e.property.tensor (direct A) (direct C)⟩

/-- An isomorphism of lifted theories is determined on the objects `direct A`.
The identity of the underlying boundary identifies the two components. -/
def liftIsoEquiv (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction)
    (𝒵₁ : FunctorialQFT.{h'} boundaryOps partitionFunction) :
    𝒵₂.Iso 𝒵₁ ≃ (lift conjugation₂ 𝒵₂).Iso (lift conjugation₂ 𝒵₁) where
  toFun := liftIso conjugation₂
  invFun := restrictIso conjugation₂ (𝒵₂ := lift conjugation₂ 𝒵₂) (𝒵₁ := lift conjugation₂ 𝒵₁)
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    funext X
    apply LinearIsometryEquiv.ext
    intro x
    have h := e.property.boundary (direct (underlying bordisms X)) X (boundaryOps.ident (underlying bordisms
      X)) x
    exact (𝒵₁.ident (underlying bordisms X) (e.val (direct (underlying bordisms X)) x)).symm.trans
      (h.symm.trans (congrArg (e.val X) (𝒵₂.ident (underlying bordisms X) x)))

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
