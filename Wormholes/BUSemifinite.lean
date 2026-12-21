module

public import Wormholes.BUTraceScalar
public import Wormholes.BUTraceCompression
public import Wormholes.BURepresentedDimension

/-!
# Semifiniteness of the positive trace

Insert the sector resolution into a positive square. Each term lies
below that square and has finite trace, since it factors through a
single occurrence. Normal summation recovers the original square.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

open scoped EndOrder

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)

theorem SectorIn.compressed_bounds (v : SectorIn X) (a : X ⟶ X) :
    0 ≤ End.of (a ≫ v.range ≫ dagger a) ∧
    End.of (a ≫ v.range ≫ dagger a) ≤ End.of (a ≫ dagger a) := by
  have hp : IsStarProjection (End.of v.range) := ⟨End.ext v.idempotent, End.ext v.self⟩
  have hl : End.of v.range ≤ 1 := sub_nonneg.mp hp.one_sub.nonneg
  have h := star_left_conjugate_le_conjugate hl (End.of a)
  rw [mul_one] at h
  exact ⟨star_left_conjugate_nonneg hp.nonneg (End.of a), h⟩

theorem SectorIn.compressed_finite (v : SectorIn X) (a : X ⟶ X) :
    positiveTrace cylinders (a ≫ v.range ≫ dagger a) ≠ ∞ := by
  let b := v.inclusion ≫ dagger a
  have he : a ≫ v.range ≫ dagger a = dagger b ≫ b := by
    simp only [b, SectorIn.range, dagger_comp, dagger_dagger, Category.assoc]
  have h := sector_of_minimal.{w} cylinders v.obj v.minimal
  rw [he, ← positiveTrace_cyclic, sectorGram_spec h b b, sectorGram_self,
    positiveTrace_smul_id cylinders _ (sq_nonneg _), dimension_sector cylinders v.minimal]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem SectorResolution.compressed_sum (d : SectorResolution X) (a : X ⟶ X) :
    HasSum (fun i : d.occurrences => weak (a ≫ i.val.range ≫ dagger a))
      (weak (a ≫ dagger a)) := by
  simpa only [Category.id_comp] using hasSum_weak_comp a (dagger a) d.normal

/-- Every nonzero positive endomorphism dominates a nonzero positive
endomorphism of finite trace. -/
theorem positiveTrace_semifinite {f : X ⟶ X} (hf : 0 ≤ End.of f) (hne : f ≠ 0) :
    ∃ g : X ⟶ X, 0 ≤ End.of g ∧ End.of g ≤ End.of f ∧
      g ≠ 0 ∧ positiveTrace cylinders g ≠ ∞ := by
  obtain ⟨d⟩ := atomic cylinders X
  have ht := (positiveTrace_eq_zero_iff cylinders hf).not.mpr hne
  obtain ⟨a,rfl⟩ := exists_square_of_nonneg hf
  have ht' := positiveTrace_sum_nonneg cylinders
    (f := fun i : d.occurrences => a ≫ i.val.range ≫ dagger a)
    (fun i => (i.val.compressed_bounds a).1) (d.compressed_sum a)
  rw [ht', tsum_eq_zero_iff] at ht
  obtain ⟨i,hi⟩ := not_forall.mp ht
  obtain ⟨hg,hl⟩ := i.val.compressed_bounds a
  exact ⟨_, hg, hl, (positiveTrace_eq_zero_iff cylinders hg).not.mp hi, i.val.compressed_finite cylinders a⟩

end Wormholes.TracePairingData.CBU
