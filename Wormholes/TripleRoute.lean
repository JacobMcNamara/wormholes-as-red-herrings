module

public import Wormholes.FusionRoute

/-!
# Routes for three fused factors

The two decompositions of a triple fusion arrow induce the corresponding
composites of fusion routes. Their compatibility uses associator naturality
and, for the left decomposition, the pentagon.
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
  {I J K L M O : ProjectorImage bordisms partitionFunction traceFolds}

/-- Route a right-associated triple fusion arrow with its trailing reference. -/
def tripleRoute (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector) (o : O.HSProjector)
    (f : L ⟶ symmetricLaws.prod I (symmetricLaws.prod J K)) : symmetricLaws.prod L O ⟶ symmetricLaws.prod I
      (symmetricLaws.prod J (symmetricLaws.prod K O)) :=
  symmetricLaws.fusionRoute i (symmetricLaws.prodHSProjector j k) o f ≫ symmetricLaws.tensorMap (𝟙 I)
    (symmetricLaws.assocIso j k o).hom

private theorem triple_tensor_right {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : B ⟶ C) :
    symmetricLaws.tensorMap (f ≫ g) (𝟙 E) = symmetricLaws.tensorMap f (𝟙 E) ≫ symmetricLaws.tensorMap g
      (𝟙 E) := by
  simpa only [Category.id_comp] using symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp
    partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing f (𝟙 E) g (𝟙 E)

private theorem triple_tensor_left {A B C E : ProjectorImage bordisms partitionFunction traceFolds}
    (f : A ⟶ B) (g : B ⟶ C) :
    symmetricLaws.tensorMap (𝟙 E) (f ≫ g) = symmetricLaws.tensorMap (𝟙 E) f ≫ symmetricLaws.tensorMap
      (𝟙 E) g := by
  simpa only [Category.id_comp] using symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp
    partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing (𝟙 E) f (𝟙 E) g

/-- Decomposing the last two factors gives successive right fusion routes. -/
theorem tripleRoute_right (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector)
    (m : M.HSProjector) (o : O.HSProjector) (f : M ⟶ symmetricLaws.prod J K) (g : L ⟶ symmetricLaws.prod I M) :
    symmetricLaws.tripleRoute i j k o (g ≫ symmetricLaws.tensorMap (𝟙 I) f) =
      symmetricLaws.fusionRoute i m o g ≫ symmetricLaws.tensorMap (𝟙 I) (symmetricLaws.fusionRoute j k o f) := by
  have hn := symmetricLaws.assocIso_natural i m o i (symmetricLaws.prodHSProjector j k) o (𝟙 I) f (𝟙 O)
  simp only [tripleRoute, fusionRoute, symmetricLaws.triple_tensor_right, symmetricLaws.triple_tensor_left,
    Category.assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (symmetricLaws.tensorMap (𝟙 I) f) (𝟙 O))
    (symmetricLaws.assocIso i (symmetricLaws.prodHSProjector j k) o).hom, hn, Category.assoc]

/-- Decomposing the first two factors gives successive left fusion routes. -/
theorem tripleRoute_left (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector)
    (m : M.HSProjector) (o : O.HSProjector) (hp : symmetricLaws.AssocPentagon (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds))
    (f : M ⟶ symmetricLaws.prod I J) (g : L ⟶ symmetricLaws.prod M K) :
    symmetricLaws.tripleRoute i j k o (g ≫ symmetricLaws.tensorMap f (𝟙 K) ≫
      (symmetricLaws.assocIso i j k).hom) =
      symmetricLaws.fusionRoute m k o g ≫ symmetricLaws.fusionRoute i j (symmetricLaws.prodHSProjector k o)
        f := by
  have hn := symmetricLaws.assocIso_natural m k o (symmetricLaws.prodHSProjector i j) k o f (𝟙 K) (𝟙 O)
  simp only [TensorData.PartialComposition.tensorHom_id] at hn
  simp only [tripleRoute, fusionRoute, symmetricLaws.triple_tensor_right, Category.assoc]
  rw [← hp i j k o]
  rw [← Category.assoc (symmetricLaws.tensorMap (symmetricLaws.tensorMap f (𝟙 K)) (𝟙 O))
    (symmetricLaws.assocIso (symmetricLaws.prodHSProjector i j) k o).hom, hn, Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
