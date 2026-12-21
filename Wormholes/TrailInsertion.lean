module

public import Wormholes.InsertionMorphism
public import Wormholes.InsertionWithRightFactor
public import Wormholes.PartialDualityCylinders

/-!
# Insertion with an independent prefix or suffix

For a suffix the two changes of order cancel by naturality and the hexagon,
leaving only reassociation before the original insertion.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K V J : ProjectorImage bordisms partitionFunction traceFolds} {diagrams₁ : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors K diagrams₁) (k : K.HSProjector) (v : V.HSProjector)
  (j : J.HSProjector) (diagrams₂ : MorphismDiagrams X E x)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

attribute [local irreducible] tensor eval matrixSpace

include hi hh in
theorem trailFirst_insert (hs : symmetricLaws.DualityTensorIdentity v k) (a : κ) (f : J ⟶ symmetricLaws.prod
    (Y a) V) :
    A.trailFirst k v j (symmetricLaws.prodHSProjector k j) (𝟙 _) a f =
      symmetricLaws.tensorMap (𝟙 K) f ≫ (symmetricLaws.assocIso k (y a) v).inv ≫
        symmetricLaws.tensorMap (A.insertion k a) (𝟙 V) := by
  have hinv : (symmetricLaws.swapIso (y (A.withFactor a)) v).inv = (symmetricLaws.swapIso v (y
    (A.withFactor a))).hom := by
    apply (cancel_epi (symmetricLaws.swapIso (y (A.withFactor a)) v).hom).mp
    rw [Iso.hom_inv_id, symmetricLaws.swapIso_comp hi]
  have hn : symmetricLaws.tensorMap (𝟙 V) (A.insertion k a) ≫ (symmetricLaws.swapIso v (y (A.withFactor
    a))).hom =
      (symmetricLaws.swapIso v (symmetricLaws.prodHSProjector k (y a))).hom ≫ symmetricLaws.tensorMap
        (A.insertion k a) (𝟙 V) :=
    symmetricLaws.swapIso_natural v (symmetricLaws.prodHSProjector k (y a)) v (y (A.withFactor a)) (𝟙 V)
      (A.insertion k a)
  have hc : symmetricLaws.tensorMap (𝟙 K) (f ≫ (symmetricLaws.swapIso (y a) v).hom) ≫
      symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.swapIso v (y a)).hom = symmetricLaws.tensorMap (𝟙 K) f := by
    simp only [BoundaryOps.SymmetricLaws.tensorMap, ← TensorData.PartialComposition.tensorHom_comp,
      Category.assoc, symmetricLaws.swapIso_comp hi, Category.comp_id]
  rw [trailFirst, A.passFirst_insert k v j hs, hinv, Category.assoc, Category.assoc,
    hn, ← Category.assoc (symmetricLaws.headSwap k v (y a)).hom, symmetricLaws.headSwap_swap v k (y a) hi hh,
    Category.assoc (symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.swapIso v (y a)).hom), ← Category.assoc, hc]

include hi hh in
theorem insertion_withSuffix (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k) (i : ι) (a : κ) :
    (A.withSuffix k diagrams₂ hs).insertion k (a, i) =
      (symmetricLaws.assocIso k (y a) (x i)).inv ≫ symmetricLaws.tensorMap (A.insertion k a) (𝟙 (X i)) := by
  change A.trailFirst k (x i) (symmetricLaws.prodHSProjector (y a) (x i))
    (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector (y a) (x i))) (𝟙 _) a (𝟙 _) = _
  rw [A.trailFirst_insert k (x i) _ hi hh (hs i)]
  simp only [BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_id,
    Category.id_comp]

theorem insertion_withPrefix (hs : ∀ i, symmetricLaws.DualityTensorIdentity (x i) k) (i : ι) (a : κ) :
    (A.withPrefix k diagrams₂ hs).insertion k (i, a) =
      (symmetricLaws.headSwap k (x i) (y a)).hom ≫ symmetricLaws.tensorMap (𝟙 (X i)) (A.insertion k a) := by
  change A.passFirst k (x i) (symmetricLaws.prodHSProjector (x i) (y a))
    (symmetricLaws.prodHSProjector k (symmetricLaws.prodHSProjector (x i) (y a))) (𝟙 _) a (𝟙 _) = _
  rw [A.passFirst_insert k (x i) _ (hs i)]
  simp only [BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_id,
    Category.id_comp]

end Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion
