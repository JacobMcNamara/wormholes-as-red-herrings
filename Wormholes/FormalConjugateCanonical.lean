module

public import Wormholes.FormalConjugateInvariance
public import Wormholes.FormalConjugateCoefficient

/-!
# The antiunitary 𝒯̂ on every theory over formal conjugates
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

/-- Transport along the two identity-labelled identifications supplied
by the boundary groupoid of the lifted system. -/
def canonical (X : FormalBoundary Obj) : 𝒵₁.evolution.stateSpace X ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace X.bar :=
  ((𝒵₁.map (forget conjugation₂ X)).trans (lifted𝒯 conjugation₂ (restrict conjugation₂ 𝒵₁) X)).trans (𝒵₁.map
    (forget conjugation₂ X.bar)).symm

theorem canonical_forget (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    𝒵₁.map (forget conjugation₂ X.bar) (canonical conjugation₂ 𝒵₁ X x) =
      lifted𝒯 conjugation₂ (restrict conjugation₂ 𝒵₁) X (𝒵₁.map (forget conjugation₂ X) x) :=
  (𝒵₁.map (forget conjugation₂ X.bar)).apply_symm_apply _

theorem canonical_natural (f : (source boundaryGeometry).Hom X Y) (x : 𝒵₁.evolution.stateSpace X) :
    𝒵₁.evolution.op ((conjugation conjugation₂).conj f) (canonical conjugation₂ 𝒵₁ X x) =
      canonical conjugation₂ 𝒵₁ Y (𝒵₁.evolution.op f x) := by
  apply (𝒵₁.map (forget conjugation₂ Y.bar)).injective
  have hn := (forgetIso conjugation₂ 𝒵₁).property.natural X.bar Y.bar ((conjugation conjugation₂).conj f)
    (canonical conjugation₂ 𝒵₁ X x)
  refine hn.trans ?_
  change (lift conjugation₂ (restrict conjugation₂ 𝒵₁)).evolution.op ((conjugation conjugation₂).conj f)
      (𝒵₁.map (forget conjugation₂ X.bar) (canonical conjugation₂ 𝒵₁ X x)) = _
  erw [canonical_forget,canonical_forget]
  have h := (forgetIso conjugation₂ 𝒵₁).property.natural X Y f x
  exact (natural conjugation₂ (restrict conjugation₂ 𝒵₁) (X := X) (Y := Y) f _).trans
    (congrArg (lifted𝒯 conjugation₂ (restrict conjugation₂ 𝒵₁) Y) h.symm)

theorem canonical_square (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    canonical conjugation₂ 𝒵₁ X.bar (canonical conjugation₂ 𝒵₁ X x) = ((bar_sq X).symm ▸ x :
      𝒵₁.evolution.stateSpace X.bar.bar) := by
  apply (𝒵₁.map (forget conjugation₂ X.bar.bar)).injective
  erw [canonical_forget,canonical_forget, square]
  cases X <;> rfl

theorem canonical_iso (𝒵₁' : FunctorialQFT.{h'} (ops conjugation₂)
    (partition boundaryGeometry partitionFunction))
    (e : 𝒵₁.Iso 𝒵₁') (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    e.val X.bar (canonical conjugation₂ 𝒵₁ X x) = canonical conjugation₂ 𝒵₁' X (e.val X x) := by
  apply (𝒵₁'.map (forget conjugation₂ X.bar)).injective
  have h := e.property.boundary X.bar (direct (underlying bordisms X.bar)) (forget conjugation₂ X.bar)
    (canonical conjugation₂ 𝒵₁ X x)
  refine h.symm.trans ?_
  change e.val (direct (underlying bordisms X.bar)) (𝒵₁.map (forget conjugation₂ X.bar)
    (canonical conjugation₂ 𝒵₁ X x)) = _
  erw [canonical_forget,canonical_forget]
  exact (iso conjugation₂ (restrict conjugation₂ 𝒵₁) (restrict conjugation₂ 𝒵₁')
    (restrictIso conjugation₂ e) X _).trans
    (congrArg (lifted𝒯 conjugation₂ (restrict conjugation₂ 𝒵₁') X) (e.property.boundary X _
      (forget conjugation₂ X) x))

theorem canonical_lift (X : FormalBoundary Obj) (x : 𝒵₂.evolution.stateSpace (underlying bordisms X)) :
    canonical conjugation₂ (lift conjugation₂ 𝒵₂) X x = lifted𝒯 conjugation₂ 𝒵₂ X x := by
  have h := canonical_forget conjugation₂ (lift conjugation₂ 𝒵₂) X x
  change 𝒵₂.map (boundaryOps.ident (underlying bordisms X.bar)) _ =
    lifted𝒯 conjugation₂ 𝒵₂ X (𝒵₂.map (boundaryOps.ident (underlying bordisms X)) x) at h
  erw [𝒵₂.ident,𝒵₂.ident] at h
  exact h

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
