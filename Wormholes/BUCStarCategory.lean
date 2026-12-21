module

public import Wormholes.BUPositivity
public import WStar.Category

/-!
# The C*- and W*-category structures on the projection completion

Register the existing dagger, operator norm, rectangular positivity and
coefficient preduals with Tau Ceti's C*-category and the W*-category interface.
Use `open scoped Wormholes.TracePairingData.CBU` to activate both instances.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- In the source endomorphism algebra, the dagger square of a rectangular
arrow can be written as the dagger square of an endomorphism. -/
theorem exists_self_comp_dagger_eq (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g :=
  exists_square_of_nonneg (nonneg_dagger_square f)

private theorem homCore (X Y : CBU.{w} bordisms partitionFunction traceFolds) : NormedSpace.Core ℂ (X ⟶ Y) where
  norm_nonneg := norm_nonneg
  norm_smul := norm_smul
  norm_triangle := norm_add_le
  norm_eq_zero_iff _ := norm_eq_zero

/-- Transport completeness to the metric built from the same norm. -/
private theorem complete_of_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (core : NormedSpace.Core ℂ E) :
    letI := NormedAddCommGroup.ofCore core
    CompleteSpace E := by
  have h : (NormedAddCommGroup.ofCore core).toPseudoMetricSpace =
      (inferInstance : NormedAddCommGroup E).toPseudoMetricSpace := by
    ext f g
    exact (dist_eq_norm_neg_add f g).symm
  convert ‹CompleteSpace E› using 2

/-- Tau Ceti's C*-category interface on the existing dagger and norms. -/
scoped instance cStarCategory : TauCeti.CStarCategory (CBU.{w} bordisms partitionFunction traceFolds) where
  normedSpaceCore := homCore
  completeSpace X Y := complete_of_core (homCore X Y)
  norm_comp_le f g := (comp_norm_le f g).trans_eq (mul_comm _ _)
  norm_mul_self_le f := by
    change ‖f‖ * ‖f‖ ≤ ‖f ≫ dagger f‖
    rw [cstar_identity, pow_two]
  exists_self_comp_dagger_eq := exists_self_comp_dagger_eq

/-- The coefficient preduals of supported arrows give the W*-category
structure for the same complex linear category. -/
scoped instance wStarCategory : WStar.WStarCategory (CBU.{w} bordisms partitionFunction traceFolds) where
  exists_predual X Y := ⟨Predual X Y, predualGroup X Y, predualSpace X Y, complete_predual X Y,
    (homDual X Y).toLinearEquiv, (homDual X Y).norm_map⟩

end Wormholes.TracePairingData.CBU
