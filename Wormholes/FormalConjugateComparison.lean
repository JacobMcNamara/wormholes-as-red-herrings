module

public import Wormholes.FormalConjugateCounit
public import Wormholes.FormalConjugateIsos
public import Wormholes.QFTIsoOperations

/-!
# Restriction identifies all isomorphisms of QFTs on formal boundaries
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

variable (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction))
    (𝒵₁' : FunctorialQFT.{h'} (ops conjugation₂) (partition boundaryGeometry partitionFunction))

/-- A comparison on the objects `direct A` extends by naturality for the
isomorphism from X to `direct (underlying bordisms X)` induced by the identity. -/
def extendIso (e : (restrict conjugation₂ 𝒵₁).Iso (restrict conjugation₂ 𝒵₁')) : 𝒵₁.Iso 𝒵₁' :=
  FunctorialQFT.composeIso (forgetIso conjugation₂ 𝒵₁)
    (FunctorialQFT.composeIso (liftIso conjugation₂ e) (FunctorialQFT.inverseIso (forgetIso conjugation₂ 𝒵₁')))

theorem extend_apply (e : (restrict conjugation₂ 𝒵₁).Iso (restrict conjugation₂ 𝒵₁')) (X : FormalBoundary Obj)
    (x : 𝒵₁.evolution.stateSpace X) :
    (extendIso conjugation₂ 𝒵₁ 𝒵₁' e).val X x =
      (𝒵₁'.map (forget conjugation₂ X)).symm (e.val (underlying bordisms X)
        (𝒵₁.map (forget conjugation₂ X) x)) := rfl

/-- Full faithfulness of restriction including both tensor and grading constraints. -/
def restrictIsoEquiv : 𝒵₁.Iso 𝒵₁' ≃ (restrict conjugation₂ 𝒵₁).Iso (restrict conjugation₂ 𝒵₁') where
  toFun := restrictIso conjugation₂
  invFun := extendIso conjugation₂ 𝒵₁ 𝒵₁'
  left_inv e := by
    apply Subtype.ext
    funext X
    apply LinearIsometryEquiv.ext
    intro x
    erw [extend_apply]
    exact (𝒵₁'.map (forget conjugation₂ X)).symm_apply_eq.mpr
      (e.property.boundary X (direct (underlying bordisms X)) (forget conjugation₂ X) x)
  right_inv e := by
    apply Subtype.ext
    funext A
    apply LinearIsometryEquiv.ext
    intro x
    change (extendIso conjugation₂ 𝒵₁ 𝒵₁' e).val (direct A) x = e.val A x
    erw [extend_apply]
    apply (𝒵₁'.map (forget conjugation₂ (direct A))).symm_apply_eq.mpr
    exact (congrArg (e.val A) (𝒵₁.ident (direct A) x)).trans (𝒵₁'.ident (direct A) _).symm

theorem uniqueness : Nonempty (𝒵₁.Iso 𝒵₁') :=
  (conjugation₂.uniqueness (restrict conjugation₂ 𝒵₁) (restrict conjugation₂ 𝒵₁')).map (restrictIsoEquiv
    conjugation₂ 𝒵₁ 𝒵₁').symm

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
