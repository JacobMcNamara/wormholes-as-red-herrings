module

public import Wormholes.GeometricAntiunitarySquare

/-!
# A test for a natural antiunitary with prescribed square

The auxiliary question here is whether a natural family T can
satisfy T_Ā T_A = the operator of (ρ_{Ā}^∨)⁻¹ ∘ ρ_A. In the
Pin⁺ convention this right hand side is fermion parity.
The antiunitary 𝒯̂_A of Definition 4.6 has 𝒯̂_Ā 𝒯̂_A = 1.

Composing 𝒯̂_A with an arbitrary unitary of ℋ̃_A parametrizes the
possible T_A. Naturality and the prescribed square give the two
equations below for the unitary family. This test imposes no
condition on a QFT in Theorem 1.1.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} {partitionFunction :
    PartitionFunction bordisms.reflection}
  (hermitianStructure : HermitianStructure boundaryGeometry) (Y : Diagrams boundaryGeometry)
    (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)

/-- Ask for a natural antiunitary whose square acts by
(ρ_{Ā}^∨)⁻¹ ∘ ρ_A. -/
def HermitianStructure.HasAntiunitaryWithPrescribedSquare : Prop :=
  ∃ T : ∀ A, 𝒵.evolution.stateSpace A ≃ₗᵢ⋆[ℂ] 𝒵.evolution.stateSpace (bordisms.bar A),
    (∀ {A C} (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A), 𝒵.evolution.op (conjugation.conj f)
      (T A x) = T C (𝒵.evolution.op f x)) ∧
      ∀ A (x : 𝒵.evolution.stateSpace A), T (bordisms.bar A) (T A x) =
        𝒵.map (hermitianStructure.inverseDualCompRho A) x

/-- The equations for the unitary family in T_A = 𝒯̂_A ∘ u_A. -/
def Diagrams.HasParityCorrection : Prop :=
  ∃ u : ∀ A, 𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace A,
    (∀ {A C} (f : bordisms.Hom A C) (x : 𝒵.evolution.stateSpace A), 𝒵.evolution.op f (u A x) =
      u C (𝒵.evolution.op f x)) ∧
      ∀ A (x : 𝒵.evolution.stateSpace A), u (bordisms.bar A) (Y.𝒯 𝒵 A (u A x)) = Y.𝒯 𝒵 A ((𝒵.grade A).parity x)

namespace HermitianStructure

/-- Compute 𝒯̂_Ā 𝒯̂_A (−1)^F̂_A on any vector. -/
theorem 𝒯_𝒯_parity (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    Y.𝒯 𝒵 (bordisms.bar A) (Y.𝒯 𝒵 A ((𝒵.grade A).parity x)) = 𝒵.map (hermitianStructure.inverseDualCompRho
      A) x := by
  have h := hermitianStructure.𝒯_square_after_inverseDualCompRho Y 𝒵 A ((𝒵.grade A).parity x)
  rw [(𝒵.grade A).involutive] at h
  exact (𝒵.map (hermitianStructure.inverseDualCompRho A)).symm_apply_eq.mp h

/-- Equivalence of the two existence questions. -/
theorem hasAntiunitaryWithPrescribedSquare_iff : hermitianStructure.HasAntiunitaryWithPrescribedSquare 𝒵 ↔
    Y.HasParityCorrection 𝒵 := by
  constructor
  · rintro ⟨T, hn, hs⟩
    let u : ∀ A, 𝒵.evolution.stateSpace A ≃ₗᵢ[ℂ] 𝒵.evolution.stateSpace A := fun A => (T A).trans (Y.𝒯 𝒵 A).symm
    have h (A : Obj) (x : 𝒵.evolution.stateSpace A) : Y.𝒯 𝒵 A (u A x) = T A x :=
      (Y.𝒯 𝒵 A).apply_symm_apply _
    refine ⟨u, ?_, ?_⟩
    · intro A C f x
      apply (Y.𝒯 𝒵 C).injective
      rw [← Y.𝒯_natural 𝒵 f, h, h, hn]
    · intro A x
      apply (Y.𝒯 𝒵 (bordisms.bar A)).injective
      rw [h, h, hs, hermitianStructure.𝒯_𝒯_parity Y 𝒵]
  · rintro ⟨u, hn, hs⟩
    refine ⟨fun A => (u A).trans (Y.𝒯 𝒵 A), ?_, ?_⟩
    · intro A C f x
      change 𝒵.evolution.op (conjugation.conj f) (Y.𝒯 𝒵 A (u A x)) = Y.𝒯 𝒵 C (u C (𝒵.evolution.op f x))
      rw [Y.𝒯_natural, hn]
    · intro A x
      change Y.𝒯 𝒵 (bordisms.bar A) (u (bordisms.bar A) (Y.𝒯 𝒵 A (u A x))) = _
      rw [hs, hermitianStructure.𝒯_𝒯_parity Y 𝒵]

end HermitianStructure
end Wormholes.Bordisms
