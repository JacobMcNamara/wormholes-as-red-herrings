module

public import Wormholes.BUDaggerNormal
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.CStarAlgebra.Category.Basic

/-!
# Endomorphisms of every baby universe object are W*-algebras

Use Mathlib's categorical endomorphism ring, with multiplication in the
usual operator order. Its involution is the category dagger and its norm
is the uniform operator norm already constructed on the hom space.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (X : CBU.{w} bordisms partitionFunction traceFolds)

/-- Use the same hom norm and induced metric as Tau Ceti's endomorphism
algebra. This construction precedes the proof of rectangular positivity. -/
theorem endCore : NormedSpace.Core ℂ (End X) where
  norm_nonneg f := norm_nonneg f.asHom
  norm_smul c f := norm_smul c f.asHom
  norm_triangle f g := norm_add_le f.asHom g.asHom
  norm_eq_zero_iff f := by
    change ‖f.asHom‖ = 0 ↔ f = 0
    rw [norm_eq_zero, End.ext_iff, End.zero_asHom]

instance endNormedRing : NormedRing (End X) :=
  { (inferInstance : Ring (End X)), NormedAddCommGroup.ofCore (endCore X) with
    norm_mul_le := fun f g => comp_norm_le g.asHom f.asHom }

instance endNormedAlgebra : NormedAlgebra ℂ (End X) where
  toAlgebra := inferInstance
  norm_smul_le c f := norm_smul_le c f.asHom

def endIsometry : End X ≃ₗᵢ[ℂ] (X ⟶ X) where
  toLinearEquiv := End.linearEquiv
  norm_map' _ := rfl

instance endComplete : CompleteSpace (End X) := by
  apply (endIsometry X).isometry.isUniformInducing.completeSpace
  rw [(endIsometry X).surjective.range_eq]
  exact isComplete_univ

/-- Compatibility name for the star ring induced by Tau Ceti's dagger. -/
abbrev endStarRing : StarRing (End X) := inferInstance

/-- Compatibility name for the conjugate scalar action on endomorphisms. -/
abbrev endStarModule : StarModule ℂ (End X) := inferInstance

instance endCStarAlgebra : CStarAlgebra (End X) where
  norm_mul_self_le f := by
    change ‖f.asHom‖ * ‖f.asHom‖ ≤ ‖f.asHom ≫ dagger f.asHom‖
    rw [cstar_identity, pow_two]

/-- The dual identification for the categorical endomorphism algebra.
Mathlib specifies a conjugate-linear isometry, obtained by composing the
linear dual identification with the existing isometric involution. -/
def endDual : StrongDual ℂ (Predual X X) ≃ₗᵢ⋆[ℂ] End X :=
  ((homDual X X).symm.trans (daggerIsometry X X)).trans (endIsometry X).symm

instance endWStarAlgebra : WStarAlgebra (End X) where
  exists_predual := ⟨Predual X X, predualGroup X X, predualSpace X X, complete_predual X X,
    ⟨endDual X⟩⟩

end Wormholes.TracePairingData.CBU
