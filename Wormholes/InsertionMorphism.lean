module

public import Wormholes.InsertionSymmetry
public import Wormholes.InsertionWithLeftFactor

/-!
# The arrow underlying positive insertion
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  {symmetricLaws : boundaryOps.SymmetricLaws} {sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds}
  {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}


  {J O V : ProjectorImage bordisms partitionFunction traceFolds}
  (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector) (v : V.HSProjector)
  (j : J.HSProjector) (o : O.HSProjector)

namespace TensorInsertion

/-- The arrow on a label which determines every positive insertion. -/
def insertion (a : κ) : symmetricLaws.prod K (Y a) ⟶ Y (A.withFactor a) :=
  A.insertHom (y a) (symmetricLaws.prodHSProjector k (y a)) (𝟙 _) a (𝟙 _)

theorem first_insert (r : symmetricLaws.prod K J ⟶ O) (a : κ) (f : J ⟶ Y a) :
    A.insertHom j o r a f =
      imageDagger partitionFunction traceFolds r ≫ symmetricLaws.tensorMap (𝟙 K) f ≫ A.insertion k a := by
  have h := A.natural (y a) (symmetricLaws.prodHSProjector k (y a)) j o (𝟙 _) r f
    (imageDagger partitionFunction traceFolds r ≫ symmetricLaws.tensorMap (𝟙 K) f) (by
      simp only [imageDagger_comp, imageDagger_invol,
        BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.dagger_tensorHom,
        imageDagger_id, Category.id_comp]) a (𝟙 _)
  simpa only [Category.comp_id, Category.assoc, insertion] using h

theorem first_insert_id (a : κ) (f : J ⟶ Y a) :
    A.insertHom j (symmetricLaws.prodHSProjector k j) (𝟙 _) a f =
      symmetricLaws.tensorMap (𝟙 K) f ≫ A.insertion k a := by
  rw [A.first_insert k, imageDagger_id, Category.id_comp]

theorem passFirst_insert (hs : symmetricLaws.DualityTensorIdentity v k) (a : κ) (f : J ⟶ symmetricLaws.prod V
    (Y a)) :
    A.passFirst k v j (symmetricLaws.prodHSProjector k j) (𝟙 _) a f =
      symmetricLaws.tensorMap (𝟙 K) f ≫ (symmetricLaws.headSwap k v (y a)).hom ≫
        symmetricLaws.tensorMap (𝟙 V) (A.insertion k a) := by
  have inv : Function.LeftInverse (symmetricLaws.undoDualizeFirstOutput (y (A.withFactor a)) v
    (symmetricLaws.prodHSProjector k j))
      (symmetricLaws.dualizeFirstOutput (y (A.withFactor a)) v (symmetricLaws.prodHSProjector k j)) :=
    symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput (y (A.withFactor a)) v
      (symmetricLaws.prodHSProjector k j)
  apply inv.injective
  rw [A.dualizeFirstOutput_passFirst, A.first_insert k, ← Category.assoc (symmetricLaws.tensorMap (𝟙 K) f),
    ← symmetricLaws.dualizeFirstOutput_post (symmetricLaws.prodHSProjector k (y a)) (y (A.withFactor a)) v
      (symmetricLaws.prodHSProjector k j),
    symmetricLaws.dualizeFirstOutput_tensor j (y a) v k hs]
  have hr : imageDagger partitionFunction traceFolds (symmetricLaws.spectatorRef j k v (𝟙 _)) =
      (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector v)).hom := by
    simp only [BoundaryOps.SymmetricLaws.spectatorRef, BoundaryOps.SymmetricLaws.tensorMap,
      TensorData.PartialComposition.tensorHom_id, Category.comp_id, symmetricLaws.assocIso_unitary,
      imageDagger_invol]
  rw [hr, Category.assoc]

end TensorInsertion


end MorphismDiagrams
end Wormholes.TracePairingData
