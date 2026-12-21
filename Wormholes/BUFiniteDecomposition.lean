module

public import Wormholes.BUFiniteDimensionalSplit

/-!
# Finite-dimensional objects are exactly finite direct sums of sectors

Reindex the finite set of occurrences into the original indexing
universe before forming the sum. This covers multiplicities, the zero
object and small indexing universes.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 650000 in
theorem SectorResolution.reindexed_sum {ι : Type w}
    (d : SectorResolution X) (e : ι ≃ d.occurrences) :
    ∃ v : sum (fun i => ofProjector.{w} (e i).val.obj) ≅ X,
      v.inv = dagger v.hom ∧
        ∀ i, ιSum (fun k => ofProjector.{w} (e k).val.obj) i ≫ v.hom = (e i).val.inclusion := by
  refine exists_sum_unitary (Y := X) (fun k : ι => ofProjector.{w} (e k).val.obj)
    (fun i => (e i).val.inclusion) (fun i => (e i).val.isometry)
    (fun i j h => d.orthogonal (e i).property (e j).property
      (fun he => h (e.injective (Subtype.ext he)))) ?_
  intro f g h
  apply d.hom_ext
  intro k
  obtain ⟨i,rfl⟩ := e.surjective k
  exact h i

theorem finiteDimensional_iff_finite_sum (X : CBU.{w} bordisms partitionFunction traceFolds) :
    IsFiniteDimensional cylinders X ↔
      ∃ (ι : Type w) (_ : Finite ι) (A : ι → CBU.{w} bordisms partitionFunction traceFolds),
        (∀ i, IsSector (A i)) ∧ ∃ v : sum A ≅ X, v.inv = dagger v.hom := by
  constructor
  · intro hx
    obtain ⟨d⟩ := atomic cylinders X
    let _ := (finiteDimensional_iff cylinders d).mp hx
    let _ := Fintype.ofFinite d.occurrences
    let ι := ULift.{w} (Fin (Fintype.card d.occurrences))
    let e : ι ≃ d.occurrences := Equiv.ulift.trans (Fintype.equivFin _).symm
    obtain ⟨v,hv,_⟩ := d.reindexed_sum e
    exact ⟨ι, inferInstance, fun i => ofProjector (e i).val.obj,
      fun i => d.sector cylinders (e i), v, hv⟩
  · rintro ⟨ι,_,A,ha,v,hv⟩
    have h := IsFiniteDimensional.sum A (fun i => (ha i).finiteDimensional cylinders)
    exact h.of_isometry v.inv (by rw [hv, dagger_dagger, ← hv, v.inv_hom_id])

end Wormholes.TracePairingData.CBU
