module

public import Wormholes.FormalConjugateGroup

/-!
# Prepared and fixed states on either presentation of a boundary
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

private theorem transfer_span {I H H' : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H'] (w : I → H) (v : I → H') (U : H ≃ₗᵢ[ℂ] H')
    (hu : ∀ i, U (w i) = v i) (x : H) (hx : x ∈ preparedSubspace w) :
    U x ∈ preparedSubspace v := by
  let p := (preparedSubspace v).comap U.toLinearEquiv.toLinearMap
  have hp : IsClosed (p : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage U.continuous
  have hs : preparedSubspace w ≤ p := by
    apply Submodule.topologicalClosure_minimal _ _ hp
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change U (w i) ∈ preparedSubspace v
    rw [hu]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
  exact hs hx

variable (𝒵₁ : FunctorialQFT.{h} (ops conjugation₂) (partition boundaryGeometry partitionFunction))

theorem forget_prepared (X : FormalBoundary Obj) (f : (source boundaryGeometry).Hom
    (source boundaryGeometry).empty X) :
    𝒵₁.map (forget conjugation₂ X) (𝒵₁.evolution.op f 𝒵₁.evolution.one) =
      (restrict conjugation₂ 𝒵₁).evolution.op (A := bordisms.empty) (B := underlying bordisms X) f
        (restrict conjugation₂ 𝒵₁).evolution.one := by
  have h := (forgetIso conjugation₂ 𝒵₁).property.natural (source boundaryGeometry).empty X f 𝒵₁.evolution.one
  erw [forgetIso_direct] at h
  exact h

theorem prepared_iff (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    x ∈ preparedSubspace (fun f : (source boundaryGeometry).Hom (source boundaryGeometry).empty X =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one) ↔
      𝒵₁.map (forget conjugation₂ X) x ∈ preparedSubspace (fun f : bordisms.Hom bordisms.empty
        (underlying bordisms X) =>
        (restrict conjugation₂ 𝒵₁).evolution.op f (restrict conjugation₂ 𝒵₁).evolution.one) := by
  let w := fun f : (source boundaryGeometry).Hom (source boundaryGeometry).empty X =>
    𝒵₁.evolution.op f 𝒵₁.evolution.one
  let v : (source boundaryGeometry).Hom (source boundaryGeometry).empty X → 𝒵₁.evolution.stateSpace (direct
    (underlying bordisms X)) := fun f =>
    (restrict conjugation₂ 𝒵₁).evolution.op f (restrict conjugation₂ 𝒵₁).evolution.one
  constructor
  · exact transfer_span w v (𝒵₁.map (forget conjugation₂ X)) (forget_prepared conjugation₂ 𝒵₁ X) x
  · intro hx
    have h := transfer_span v w (𝒵₁.map (forget conjugation₂ X)).symm
      (fun i => (𝒵₁.map (forget conjugation₂ X)).symm_apply_eq.mpr (forget_prepared conjugation₂ 𝒵₁ X i).symm)
      _ hx
    erw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h

theorem fixed_iff (X : FormalBoundary Obj) (x : 𝒵₁.evolution.stateSpace X) :
    x ∈ fixedSubspace (𝒵₁.action X) ↔
      𝒵₁.map (forget conjugation₂ X) x ∈ fixedSubspace ((restrict conjugation₂ 𝒵₁).action (underlying bordisms
        X)) := by
  refine (mem_fixedSubspace_iff (𝒵₁.action X) x).trans (Iff.trans ?_
    (mem_fixedSubspace_iff ((restrict conjugation₂ 𝒵₁).action (underlying bordisms X))
      (𝒵₁.map (forget conjugation₂ X) x)).symm)
  constructor
  · intro h g
    exact (𝒵₁.map (forget conjugation₂ X)).symm_apply_eq.mp (h ((restrictAut conjugation₂ 𝒵₁).symm g))
  · intro h g
    obtain ⟨g,rfl⟩ := (restrictAut conjugation₂ 𝒵₁).symm.surjective g
    exact (𝒵₁.map (forget conjugation₂ X)).symm_apply_eq.mpr (h g)

/-- Invariance for an arbitrary theory on labelled boundaries. All
symmetries are considered and the equality is in the given Hilbert space. -/
theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ X, (Submodule.span ℂ (Set.range (fun f : (source boundaryGeometry).Hom (source boundaryGeometry).empty
        X =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action X) := by
  refine ⟨compact conjugation₂ 𝒵₁, inferInstance, inferInstance, ?_⟩
  intro X
  apply Submodule.ext
  intro x
  exact (prepared_iff conjugation₂ 𝒵₁ X x).trans
    ((SetLike.ext_iff.mp ((conjugation₂.invariance (restrict conjugation₂ 𝒵₁)).2.2.2 (underlying bordisms
      X)) _).trans
      (fixed_iff conjugation₂ 𝒵₁ X x).symm)

end ConjugationConvention.FormalBoundary

end Wormholes.Bordisms
