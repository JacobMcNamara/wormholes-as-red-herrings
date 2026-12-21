module

public import Wormholes.BUFiniteResolution
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUTensorCornerUnit

/-!
# Recovering a coevaluation from its restrictions

When a preparation slides through each inclusion of a finite
resolution, the sum of the transported component preparations is the
given preparation. The sum on the conjugate leg uses the conjugate
inclusions with their own adjoints.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

namespace SectorResolution

variable (d : SectorResolution X) [Fintype d.occurrences]

theorem redirectSumUnitary_coev
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ barObject symmetricLaws unitorLaws X)
    (h : ∀ i, c i ≫ (i.val.inclusion ⊠ₘ 𝟙 _) = b ≫ (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger i.val.inclusion))) :
    (∑ i : d.occurrences, c i ≫ (i.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws i.val.inclusion)) = b := by
  have he (i : d.occurrences) :
      c i ≫ (i.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws i.val.inclusion) =
      b ≫ (𝟙 X ⊠ₘ (dagger (barMap symmetricLaws unitorLaws i.val.inclusion) ≫ barMap symmetricLaws unitorLaws
        i.val.inclusion)) := by
    have e := congrArg (fun z => z ≫ (𝟙 X ⊠ₘ barMap symmetricLaws unitorLaws i.val.inclusion)) (h i)
    simpa only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id,
      barMap_dagger] using e
  simp_rw [he]
  rw [← Preadditive.comp_sum, ← tensorMap_sum_right, d.sum_bar_id symmetricLaws unitorLaws, tensorMap_id,
    Category.comp_id]

theorem redirectSumUnitary_evAdjoint
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws X ⊠ X)
    (h : ∀ i, c i ≫ (𝟙 _ ⊠ₘ i.val.inclusion) = b ≫ (barMap symmetricLaws unitorLaws (dagger i.val.inclusion) ⊠ₘ 𝟙 _)) :
    (∑ i : d.occurrences, c i ≫ (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ i.val.inclusion)) = b := by
  have he (i : d.occurrences) :
      c i ≫ (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ i.val.inclusion) =
      b ≫ ((dagger (barMap symmetricLaws unitorLaws i.val.inclusion) ≫ barMap symmetricLaws unitorLaws
        i.val.inclusion) ⊠ₘ 𝟙 X) := by
    have e := congrArg (fun z => z ≫ (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ 𝟙 X)) (h i)
    simpa only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id,
      barMap_dagger] using e
  simp_rw [he]
  rw [← Preadditive.comp_sum, ← tensorMap_sum_left, d.sum_bar_id symmetricLaws unitorLaws, tensorMap_id,
    Category.comp_id]

end SectorResolution
end Wormholes.TracePairingData.CBU
