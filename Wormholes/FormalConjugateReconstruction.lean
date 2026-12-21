module

public import Wormholes.FormalConjugateDetermination

/-!
# All three reconstruction conclusions on the presentation by formal conjugates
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

variable (conjugation₂ : ConjugationConvention boundaryGeometry) {partitionFunction₁ :
  PartitionFunction bordisms.reflection} (𝒵₂ : FunctorialQFT.{h} boundaryOps partitionFunction₁)
    {X Y D : FormalBoundary Obj}

/-- The canonical family on a theory with an arbitrary partition function
for formal boundaries. Positivity on the underlying boundaries is
obtained by restriction to the objects `direct A`. -/
def 𝒯 {partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection} (𝒵₁ : FunctorialQFT.{h}
    (ops conjugation₂) partitionFunction₂)
    (X : FormalBoundary Obj) : 𝒵₁.evolution.stateSpace X ≃ₗᵢ⋆[ℂ] 𝒵₁.evolution.stateSpace X.bar :=
  canonical (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂) conjugation₂ 𝒵₁ X

variable {partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection}
    (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) partitionFunction₂) (𝒵₁' : FunctorialQFT.{h'}
      (ops conjugation₂) partitionFunction₂)

theorem 𝒯_natural (f : (source boundaryGeometry).Hom X Y) (x : 𝒵₁.evolution.stateSpace X) :
    𝒵₁.evolution.op ((conjugation conjugation₂).conj f) (𝒯 conjugation₂ 𝒵₁ X x) = 𝒯 conjugation₂ 𝒵₁ Y
      (𝒵₁.evolution.op f x) :=
  canonical_natural (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂)
    conjugation₂ 𝒵₁ f x

theorem 𝒯_square (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    𝒯 conjugation₂ 𝒵₁ X.bar (𝒯 conjugation₂ 𝒵₁ X x) = ((bar_sq X).symm ▸ x :
      𝒵₁.evolution.stateSpace X.bar.bar) :=
  canonical_square (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂)
    conjugation₂ 𝒵₁ X x

theorem iso_𝒯 (e : 𝒵₁.Iso 𝒵₁') (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    e.val X.bar (𝒯 conjugation₂ 𝒵₁ X x) = 𝒯 conjugation₂ 𝒵₁' X (e.val X x) :=
  canonical_iso (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂) conjugation₂
    𝒵₁ 𝒵₁' e X x

/-- Part (a) for the source of the bordism identities, on formal conjugates. -/
theorem partA (partitionFunction₂ : PartitionFunction (source boundaryGeometry).reflection) :
    ∃ 𝒵₁ : FunctorialQFT.{max v r} (ops conjugation₂) partitionFunction₂,
      (∀ {X Y} (f : (source boundaryGeometry).Hom X Y) (x : 𝒵₁.evolution.stateSpace X),
        𝒵₁.evolution.op ((conjugation conjugation₂).conj f) (𝒯 conjugation₂ 𝒵₁ X x) = 𝒯 conjugation₂ 𝒵₁ Y
          (𝒵₁.evolution.op f x)) ∧
      (∀ X (x : 𝒵₁.evolution.stateSpace X), 𝒯 conjugation₂ 𝒵₁ X.bar (𝒯 conjugation₂ 𝒵₁ X x) =
        ((bar_sq X).symm ▸ x : 𝒵₁.evolution.stateSpace X.bar.bar)) ∧
      ∀ X (x : 𝒵₁.evolution.stateSpace X), 𝒵₁.map ((ops conjugation₂).twist X) x = (𝒵₁.grade X).parity x := by
  obtain ⟨𝒵₂⟩ := conjugation₂.diagrams.existence ((partitionEquiv boundaryGeometry).symm partitionFunction₂)
  exact ⟨lift conjugation₂ 𝒵₂, fun f x => 𝒯_natural conjugation₂ _ f x, 𝒯_square conjugation₂ _,
    spin conjugation₂ 𝒵₂⟩

/-- Part (b) includes intertwining the canonical family. -/
theorem partB :
    ∃ e : 𝒵₁.Iso 𝒵₁', ∀ X (x : 𝒵₁.evolution.stateSpace X),
      e.val X.bar (𝒯 conjugation₂ 𝒵₁ X x) = 𝒯 conjugation₂ 𝒵₁' X (e.val X x) := by
  obtain ⟨e⟩ := uniqueness (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂)
    conjugation₂ 𝒵₁ 𝒵₁'
  exact ⟨e, iso_𝒯 conjugation₂ 𝒵₁ 𝒵₁' e⟩

/-- Part (c) for every theory on this presentation. -/
theorem partC :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ X, (Submodule.span ℂ (Set.range (fun f : (source boundaryGeometry).Hom (source boundaryGeometry).empty
        X =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action X) :=
  invariance (partitionFunction := (partitionEquiv boundaryGeometry).symm partitionFunction₂) conjugation₂ 𝒵₁

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
