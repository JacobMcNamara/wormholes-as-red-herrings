module

public import Wormholes.BUDualizable
public import Wormholes.BURepresentedDimension

/-!
# When is im(P) finite-dimensional?

For a projector P ∈ 𝒜_B, tr(P†P) = tr(P) = d_{im(P)}.
The forward implication constructs the Hilbert–Schmidt morphism
representing P by summing the finitely many minimal projectors in
a sector decomposition. The converse computes the dimension from
its squared norm. See (7.36), (7.45) and (7.62).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (cylinders : bordisms.CylinderSemigroup) {A : ProjectorImage bordisms partitionFunction traceFolds}

/-- Compress the inclusions and sum the kets of their range projections. -/
def SectorResolution.hsProjector (d : SectorResolution (ofProjector.{w} A))
    [Fintype d.occurrences] : A.HSProjector := by
  let j (i : d.occurrences) : i.val.obj ⟶ A := imageCompress i.val.inclusion
  have he : ∑ i, imageDagger partitionFunction traceFolds (j i) ≫ j i = 𝟙 A := by
    apply (imageHomEquiv.{w} A A).injective
    rw [map_sum]
    change ∑ i, imageMap.{w} (imageDagger partitionFunction traceFolds (j i) ≫ j i) = imageMap.{w} (𝟙 A)
    simp only [j, imageMap_comp, imageMap_dagger, imageMap_compress, imageMap_id]
    exact d.sum_id
  let a (i : d.occurrences) := i.val.obj.hsProjector cylinders i.val.minimal
  let k (i : d.occurrences) := compose partitionFunction traceFolds A.obj i.val.obj.obj A.obj
    ((a i).outKet (j i)) ((a i).inKet (imageDagger partitionFunction traceFolds (j i)))
  have hk (i : d.occurrences) :
      regularL partitionFunction traceFolds (k i) = (imageDagger partitionFunction traceFolds (j i) ≫
        j i).val := by
    dsimp only [k]
    rw [regularL_compose, (a i).outKet_regular, (a i).inKet_regular]
    rfl
  have hp : ∑ i, (imageDagger partitionFunction traceFolds (j i) ≫ j i).val = A.projector := by
    exact ((TracePairingData.supportedSubmodule partitionFunction traceFolds A A).coe_sum
      (fun i => imageDagger partitionFunction traceFolds (j i) ≫ j i) Finset.univ).symm.trans
      (congrArg (TracePairingData.supportedSubmodule partitionFunction traceFolds A A).subtype he)
  refine ⟨∑ i, k i, ?_⟩
  rw [← hp]
  simp_rw [← hk]
  funext B
  simp only [regularL, map_sum, Finset.sum_apply]

/-- The image im(P) is finite-dimensional exactly when P is Hilbert–Schmidt. -/
theorem finite_iff_hsProjector (A : ProjectorImage bordisms partitionFunction traceFolds) :
    IsFiniteDimensional cylinders (ofProjector.{w} A) ↔ Nonempty A.HSProjector := by
  constructor
  · intro h
    obtain ⟨d⟩ := atomic cylinders (ofProjector.{w} A)
    let _ := (finiteDimensional_iff cylinders d).mp h
    let _ := Fintype.ofFinite d.occurrences
    exact ⟨d.hsProjector cylinders⟩
  · rintro ⟨a⟩
    rw [IsFiniteDimensional, dimension_of_hsProjector cylinders a]
    exact ENNReal.ofReal_ne_top

end Wormholes.TracePairingData.CBU
