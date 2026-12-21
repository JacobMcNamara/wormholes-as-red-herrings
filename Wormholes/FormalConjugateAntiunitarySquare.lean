module

public import Wormholes.FormalConjugate

/-!
# The square of 𝒯̂ on formal boundaries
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

def lifted𝒯 (X : FormalBoundary Obj) : 𝒵₂.evolution.stateSpace (underlying bordisms X) ≃ₗᵢ⋆[ℂ]
    𝒵₂.evolution.stateSpace (underlying bordisms X.bar) :=
  (conjugation₂.𝒯 𝒵₂ (underlying bordisms X)).trans (𝒵₂.map (compare boundaryGeometry X))

theorem lifted𝒯_direct (A : Obj) (x : 𝒵₂.evolution.stateSpace A) :
    lifted𝒯 conjugation₂ 𝒵₂ (direct A) x = conjugation₂.𝒯 𝒵₂ A x :=
  𝒵₂.ident (bordisms.bar A) _

theorem lifted𝒯_formalConjugate (A : Obj) (y : 𝒵₂.evolution.stateSpace (bordisms.bar A)) :
    lifted𝒯 conjugation₂ 𝒵₂ (formalConjugate A) y = (conjugation₂.𝒯 𝒵₂ A).symm y := by
  obtain ⟨x,rfl⟩ := (conjugation₂.𝒯 𝒵₂ A).surjective y
  change 𝒵₂.map (boundaryGeometry.action.inv (boundaryOps.double A)) (conjugation₂.𝒯 𝒵₂ (bordisms.bar A)
    (conjugation₂.𝒯 𝒵₂ A x)) = _
  erw [𝒵₂.map_inv_apply, LinearIsometryEquiv.symm_apply_apply]
  exact conjugation₂.diagrams.𝒯_involutive 𝒵₂ A x

theorem natural (f : bordisms.Hom (underlying bordisms X) (underlying bordisms Y))
    (x : 𝒵₂.evolution.stateSpace (underlying bordisms X)) :
    𝒵₂.evolution.op (barHom boundaryGeometry (X := X) (Y := Y) f) (lifted𝒯 conjugation₂ 𝒵₂ X x) =
      lifted𝒯 conjugation₂ 𝒵₂ Y (𝒵₂.evolution.op f x) := by
  unfold lifted𝒯 barHom
  simp only [LinearIsometryEquiv.trans_apply]
  erw [𝒵₂.post, 𝒵₂.pre_apply, conjugation₂.natural]

/-- The square of the lifted 𝒯̂ is the identity after identifying the
double conjugate with the original formal boundary. -/
theorem square (X : FormalBoundary Obj) (x : 𝒵₂.evolution.stateSpace (underlying bordisms X)) :
    lifted𝒯 conjugation₂ 𝒵₂ X.bar (lifted𝒯 conjugation₂ 𝒵₂ X x) =
      (cast (congrArg (fun Y => 𝒵₂.evolution.stateSpace (underlying bordisms Y)) (bar_sq X).symm) x) := by
  cases X with
  | direct A =>
    change lifted𝒯 conjugation₂ 𝒵₂ (formalConjugate A) (lifted𝒯 conjugation₂ 𝒵₂ (direct A) x) = x
    erw [lifted𝒯_formalConjugate, lifted𝒯_direct, LinearIsometryEquiv.symm_apply_apply]
  | formalConjugate A =>
    change lifted𝒯 conjugation₂ 𝒵₂ (direct A) (lifted𝒯 conjugation₂ 𝒵₂ (formalConjugate A) x) = x
    erw [lifted𝒯_direct, lifted𝒯_formalConjugate, LinearIsometryEquiv.apply_symm_apply]

theorem iso (𝒵₁ : FunctorialQFT.{h'} boundaryOps partitionFunction) (e : 𝒵₂.Iso 𝒵₁) (X : FormalBoundary Obj)
    (x : 𝒵₂.evolution.stateSpace (underlying bordisms X)) :
    e.val (underlying bordisms X.bar) (lifted𝒯 conjugation₂ 𝒵₂ X x) = lifted𝒯 conjugation₂ 𝒵₁ X (e.val
      (underlying bordisms X) x) := by
  unfold lifted𝒯
  simp only [LinearIsometryEquiv.trans_apply]
  erw [e.property.boundary,conjugation₂.iso_𝒯]
  rfl

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
