module

public import Wormholes.ExchangeUnit
public import Wormholes.HeadCoherence

/-!
# Fusion routes and spectator exchange

A fusion arrow is tensored with its reference and then reassociated.
These routes respect exchange, change of reference, and crossing a
spectator through the two fused factors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {I J K O O' V : ProjectorImage bordisms partitionFunction traceFolds}

/-- Route a fusion arrow into two factors retaining a trailing reference. -/
def fusionRoute (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector)
    (f : K ⟶ symmetricLaws.prod I J) : symmetricLaws.prod K O ⟶ symmetricLaws.prod I (symmetricLaws.prod J O) :=
  symmetricLaws.tensorMap f (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom

/-- Swapping the two routed factors is the route of the swapped fusion arrow. -/
theorem fusionRoute_swap (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector)
    (f : K ⟶ symmetricLaws.prod I J) :
    symmetricLaws.fusionRoute i j o f ≫ (symmetricLaws.headSwap i j o).hom =
      symmetricLaws.fusionRoute j i o (f ≫ (symmetricLaws.swapIso i j).hom) := by
  rw [fusionRoute, symmetricLaws.headSwap_hom, fusionRoute]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, tensorMap, tensorMap, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp,
    Category.id_comp]

/-- A change of trailing reference commutes with a fusion route. -/
theorem fusionRoute_natural (i : I.HSProjector) (j : J.HSProjector)
    (o : O.HSProjector) (o' : O'.HSProjector) (f : K ⟶ symmetricLaws.prod I J) (g : O ⟶ O') :
    symmetricLaws.fusionRoute i j o f ≫ symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.tensorMap (𝟙 J) g) =
      symmetricLaws.tensorMap (𝟙 K) g ≫ symmetricLaws.fusionRoute i j o' f := by
  have hn := symmetricLaws.assocIso_natural i j o i j o' (𝟙 I) (𝟙 J) g
  simp only [TensorData.PartialComposition.tensorHom_id] at hn
  simp only [fusionRoute, Category.assoc]
  rw [← hn]
  simp only [← Category.assoc, tensorMap, ← TensorData.PartialComposition.tensorHom_comp,
    Category.id_comp, Category.comp_id]

/-- A spectator crosses a fusion route by crossing each of its factors. -/
theorem fusionRoute_cross (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector)
    (v : V.HSProjector) (o : O.HSProjector) (unitorLaws : boundaryOps.UnitorLaws)
    (hc : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds) unitorLaws) (f : K ⟶ symmetricLaws.prod I J) :
    symmetricLaws.fusionRoute i j (symmetricLaws.prodHSProjector v o) f ≫
        symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.headSwap j v o).hom ≫
          (symmetricLaws.headSwap i v (symmetricLaws.prodHSProjector j o)).hom =
      (symmetricLaws.headSwap k v o).hom ≫ symmetricLaws.tensorMap (𝟙 V)
        (symmetricLaws.fusionRoute i j o f) := by
  have hs : (symmetricLaws.assocIso i j (symmetricLaws.prodHSProjector v o)).hom ≫
        symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.headSwap j v o).hom ≫
          (symmetricLaws.headSwap i v (symmetricLaws.prodHSProjector j o)).hom =
      (symmetricLaws.headSwap (symmetricLaws.prodHSProjector i j) v o).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (symmetricLaws.assocIso i j o).hom := by
    rw [hc.split]
    simp only [Category.assoc]
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp,
      Iso.inv_hom_id, TensorData.PartialComposition.tensorHom_id, Category.comp_id]
  simp only [fusionRoute, Category.assoc]
  rw [hs, ← Category.assoc, symmetricLaws.headSwap_first_natural k (symmetricLaws.prodHSProjector i j) v o f]
  simp only [Category.assoc]
  congr 1
  simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
