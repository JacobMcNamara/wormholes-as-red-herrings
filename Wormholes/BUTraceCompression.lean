module

public import Wormholes.BUTraceSum
public import Wormholes.BUMatrixProduct

/-!
# Trace of the diagonal compressions

Insert a weak-star resolution of the identity between the factors of
the opposite square. By cyclicity each trace can be taken on the object
of the corresponding compression. The formula allows arbitrary index sets
and does not require the resolution maps to be isometries.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open scoped EndOrder

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)

theorem trace_of_decomposition {ι : Type*} {Y : ι → CBU.{w} bordisms partitionFunction traceFolds}
    (a : ∀ i, Y i ⟶ X)
    (hs : HasSum (fun i => weak (dagger (a i) ≫ a i)) (weak (𝟙 X)))
    {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders f = ∑' i, positiveTrace cylinders (a i ≫ f ≫ dagger (a i)) := by
  obtain ⟨g,rfl⟩ := exists_square_of_nonneg hf
  have ht := positiveTrace_sum_squares cylinders (fun i => dagger (a i ≫ g)) (dagger g) (by
    simpa only [dagger_dagger, dagger_comp, Category.assoc, Category.id_comp] using
      hasSum_weak_comp (dagger g) g (f := fun i => dagger (a i) ≫ a i) hs)
  simp only [dagger_dagger] at ht
  rw [positiveTrace_cyclic, ht]
  apply tsum_congr
  intro i
  rw [← positiveTrace_cyclic, dagger_comp]
  simp only [Category.assoc]

theorem SectorResolution.trace_compression (d : SectorResolution X)
    {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders f = ∑' i : d.occurrences, positiveTrace cylinders (i.val.inclusion ≫ f ≫
      dagger i.val.inclusion) :=
  trace_of_decomposition cylinders (fun i : d.occurrences => i.val.inclusion) d.normal hf

theorem nonneg_compression {Y : CBU.{w} bordisms partitionFunction traceFolds} (a : Y ⟶ X)
    {f : X ⟶ X} (hf : 0 ≤ End.of f) : 0 ≤ End.of (a ≫ f ≫ dagger a) := by
  obtain ⟨g,rfl⟩ := exists_square_of_nonneg hf
  simpa only [dagger_comp, Category.assoc] using nonneg_dagger_square (a ≫ g)

end Wormholes.TracePairingData.CBU
