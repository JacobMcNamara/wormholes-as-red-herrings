module

public import Wormholes.InsertionOnRight

/-!
# Naturality in the reference survives adjoining a spectator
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

namespace TensorInsertion
variable (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
  {V V' J O J' O' : ProjectorImage bordisms partitionFunction traceFolds}
  (v : V.HSProjector) (v' : V'.HSProjector)
  (j : J.HSProjector) (o : O.HSProjector) (j' : J'.HSProjector) (o' : O'.HSProjector)

theorem reference_square (r : symmetricLaws.prod K J ⟶ O) (r' : symmetricLaws.prod K J' ⟶ O')
    (c : J' ⟶ J) (d : O' ⟶ O)
    (h : symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds c) ≫ r' = r ≫
      imageDagger partitionFunction traceFolds d) :
    symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap c (𝟙
      (symmetricLaws.dualObj v)))) ≫
      symmetricLaws.spectatorRef j' k v r' =
    symmetricLaws.spectatorRef j k v r ≫ imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap d
      (𝟙 (symmetricLaws.dualObj v))) := by
  have he := symmetricLaws.assocIso_natural k j (symmetricLaws.dualHSProjector v) k j'
    (symmetricLaws.dualHSProjector v)
    (𝟙 K) (imageDagger partitionFunction traceFolds c) (𝟙 _)
  apply (cancel_epi (symmetricLaws.assocIso k j (symmetricLaws.dualHSProjector v)).hom).1
  simp only [BoundaryOps.SymmetricLaws.spectatorRef, BoundaryOps.SymmetricLaws.tensorMap,
    TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id_assoc,
    ← TensorData.PartialComposition.tensorHom_comp, ← TensorData.PartialComposition.tensorHom_comp, h]

theorem passFirst_natural (r : symmetricLaws.prod K J ⟶ O) (r' : symmetricLaws.prod K J' ⟶ O')
    (c : J' ⟶ J) (d : O' ⟶ O)
    (h : symmetricLaws.tensorMap (𝟙 K) (imageDagger partitionFunction traceFolds c) ≫ r' = r ≫
      imageDagger partitionFunction traceFolds d)
    (a : κ) (f : J ⟶ symmetricLaws.prod V (Y a)) :
    A.passFirst k v j' o' r' a (c ≫ f) = d ≫ A.passFirst k v j o r a f := by
  have he := A.natural (symmetricLaws.prodHSProjector j (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector o (symmetricLaws.dualHSProjector v))
    (symmetricLaws.prodHSProjector j' (symmetricLaws.dualHSProjector v)) (symmetricLaws.prodHSProjector o'
      (symmetricLaws.dualHSProjector v))
    (symmetricLaws.spectatorRef j k v r) (symmetricLaws.spectatorRef j' k v r')
    (symmetricLaws.tensorMap c (𝟙 _)) (symmetricLaws.tensorMap d (𝟙 _))
    (reference_square k v j j' r r' c d h) a (symmetricLaws.dualizeFirstOutput (y a) v j f)
  rw [← symmetricLaws.undoDualizeFirstOutput_dualizeFirstOutput (y (A.withFactor a)) v o' (d ≫
    A.passFirst k v j o r a f),
    ← symmetricLaws.dualizeFirstOutput_pre (y (A.withFactor a)) v o o', A.dualizeFirstOutput_passFirst]
  unfold passFirst
  rw [← symmetricLaws.dualizeFirstOutput_pre (y a) v j j', he]


end TensorInsertion
end MorphismDiagrams
end Wormholes.TracePairingData
