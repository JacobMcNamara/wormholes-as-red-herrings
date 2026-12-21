module

public import Wormholes.PartialTrace

/-!
# Naturality and adjoints of partial traces

The defining ket pairings make both partial traces natural in their
untraced source and target. Closing a leg also commutes with dagger.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

/-- Move both outside compositions across the inner product by dagger. -/
theorem ProjectorImage.HSProjector.outKet_inner_sandwich (x : X.HSProjector)
    (cylinders : bordisms.CylinderSemigroup) (x' : X'.HSProjector) (y : Y.HSProjector)
    (a : X' ⟶ X) (b : Y ⟶ Y') (f : X ⟶ Y) (d : X' ⟶ Y') :
    inner ℂ (x'.outKet d) (x'.outKet (a ≫ f ≫ b)) =
      inner ℂ (x.outKet (imageDagger partitionFunction traceFolds a ≫ d ≫ imageDagger partitionFunction
        traceFolds b))
        (x.outKet f) := by
  have hb := x'.outKet_inner_postcomp (imageDagger partitionFunction traceFolds b) d (a ≫ f)
  have ha := x'.outKet_inner_precomp cylinders x y (imageDagger partitionFunction traceFolds a)
    (d ≫ imageDagger partitionFunction traceFolds b) f
  rw [imageDagger_invol] at hb ha
  simpa only [Category.assoc] using hb.symm.trans ha.symm

namespace BoundaryOps.SymmetricLaws

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} (symmetricLaws :
    boundaryOps.SymmetricLaws)
  {V : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (y : Y.HSProjector) (v : V.HSProjector)

/-- The right partial trace is natural in the untraced endpoints. -/
theorem rightTrace_natural (x' : X'.HSProjector) (y' : Y'.HSProjector)
    (a : X' ⟶ X) (g : symmetricLaws.prod X V ⟶ symmetricLaws.prod Y V) (b : Y ⟶ Y') :
    symmetricLaws.rightTrace x' y' v (symmetricLaws.tensorMap a (𝟙 V) ≫ g ≫ symmetricLaws.tensorMap b (𝟙 V)) =
      a ≫ symmetricLaws.rightTrace x y v g ≫ b := by
  apply x'.outKet_inner_ext
  intro d
  rw [symmetricLaws.rightTrace_pairing,
    (symmetricLaws.prodHSProjector x v).outKet_inner_sandwich cylinders (symmetricLaws.prodHSProjector x' v)
      (symmetricLaws.prodHSProjector y v), x.outKet_inner_sandwich cylinders x' y]
  have ht : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap a (𝟙 V)) ≫
      symmetricLaws.tensorMap d (𝟙 V) ≫ imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap b
        (𝟙 V)) =
      symmetricLaws.tensorMap (imageDagger partitionFunction traceFolds a ≫ d ≫
        imageDagger partitionFunction traceFolds b) (𝟙 V) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
      ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]
  rw [ht, ← symmetricLaws.rightTrace_pairing x y v]

/-- The left partial trace is natural in the untraced endpoints. -/
theorem leftTrace_natural (x' : X'.HSProjector) (y' : Y'.HSProjector)
    (a : X' ⟶ X) (g : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) (b : Y ⟶ Y') :
    symmetricLaws.leftTrace x' y' v (symmetricLaws.tensorMap (𝟙 V) a ≫ g ≫ symmetricLaws.tensorMap (𝟙 V) b) =
      a ≫ symmetricLaws.leftTrace x y v g ≫ b := by
  apply x'.outKet_inner_ext
  intro d
  rw [symmetricLaws.leftTrace_pairing,
    (symmetricLaws.prodHSProjector v x).outKet_inner_sandwich cylinders (symmetricLaws.prodHSProjector v x')
      (symmetricLaws.prodHSProjector v y), x.outKet_inner_sandwich cylinders x' y]
  have ht : imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 V) a) ≫
      symmetricLaws.tensorMap (𝟙 V) d ≫ imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap
        (𝟙 V) b) =
      symmetricLaws.tensorMap (𝟙 V) (imageDagger partitionFunction traceFolds a ≫ d ≫
        imageDagger partitionFunction traceFolds b) := by
    simp only [tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id,
      ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]
  rw [ht, ← symmetricLaws.leftTrace_pairing x y v]

/-- Closing the right factor commutes with taking the categorical dagger. -/
theorem rightTrace_dagger (g : symmetricLaws.prod X V ⟶ symmetricLaws.prod Y V) :
    imageDagger partitionFunction traceFolds (symmetricLaws.rightTrace x y v g) =
      symmetricLaws.rightTrace y x v (imageDagger partitionFunction traceFolds g) := by
  simp only [symmetricLaws.rightTrace_counit, imageDagger_comp, imageDagger_invol,
    tensorMap, TensorData.PartialComposition.dagger_tensorHom, imageDagger_id, Category.assoc]

/-- Closing the left factor commutes with taking the categorical dagger. -/
theorem leftTrace_dagger (g : symmetricLaws.prod V X ⟶ symmetricLaws.prod V Y) :
    imageDagger partitionFunction traceFolds (symmetricLaws.leftTrace x y v g) =
      symmetricLaws.leftTrace y x v (imageDagger partitionFunction traceFolds g) := by
  change imageDagger partitionFunction traceFolds (symmetricLaws.rightTrace x y v _) =
    symmetricLaws.rightTrace y x v _
  rw [symmetricLaws.rightTrace_dagger]
  congr 1
  simp only [imageDagger_comp, symmetricLaws.swapIso_unitary, imageDagger_invol,
    Category.assoc]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
