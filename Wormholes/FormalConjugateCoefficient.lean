module

public import Wormholes.AntiunitaryDetermination
public import Wormholes.FormalConjugateTheory

/-!
# The ket bordisms |C_A(t)⟩_Bord for t > 0 determine 𝒯̂ on formal conjugates
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.ConjugationConvention.FormalBoundary

open TracePairingData

universe u v r i a h

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation₁ : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation₁)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (conjugation₂ : ConjugationConvention boundaryGeometry)
    {partitionFunction : PartitionFunction bordisms.reflection}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- The comparison on the conjugate output of the ket bordism is exactly the one in the lifted antiunitary. -/
theorem coefficient (X : FormalBoundary Obj) (t : ℝ) (ht' : 0 < t)
    (x : (lift conjugation₂ 𝒵).evolution.stateSpace X) (y : (lift conjugation₂ 𝒵).evolution.stateSpace X.bar) :
    inner ℂ y (lifted𝒯 conjugation₂ 𝒵 X ((lift conjugation₂ 𝒵).evolution.op ((collars boundaryGeometry).cyl
      X t) x)) =
      inner ℂ ((lift conjugation₂ 𝒵).tensor X X.bar (HilbertTensor.pure x y))
        ((lift conjugation₂ 𝒵).evolution.op ((source boundaryGeometry).ketBordism X X
          ((collars boundaryGeometry).cyl X t)) (lift conjugation₂ 𝒵).evolution.one) := by
  change 𝒵.evolution.stateSpace (underlying bordisms X) at x
  change 𝒵.evolution.stateSpace (underlying bordisms X.bar) at y
  change inner ℂ y (𝒵.map (compare boundaryGeometry X)
      (conjugation₂.𝒯 𝒵 (underlying bordisms X) (𝒵.evolution.op (cylinders.cyl (underlying bordisms X) t) x))) =
    inner ℂ (𝒵.tensor (underlying bordisms X) (underlying bordisms X.bar) (HilbertTensor.pure x y))
      (𝒵.evolution.op (ketBordism boundaryGeometry X X (cylinders.cyl (underlying bordisms X) t))
        𝒵.evolution.one)
  obtain ⟨z, rfl⟩ := (𝒵.map (compare boundaryGeometry X)).surjective y
  have hp := 𝒵.pair (boundaryOps.ident (underlying bordisms X)) (compare boundaryGeometry X) x z
  rw [𝒵.ident] at hp
  erw [ketBordism_apply, 𝒵.post, ← hp, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map]
  exact conjugation₂.coefficient 𝒵 (underlying bordisms X) t ht' x z

end Wormholes.Bordisms.ConjugationConvention.FormalBoundary
