module

public import Wormholes.BUImageTensor

/-!
# Transporting diagrams of projected boundaries into the completion

A comparison arrow identifies the chosen object with a one-term
projection image. Commuting squares compose and tensor. Tensoring
includes the comparison between the two realizations of disjoint union.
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
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- A square over the fully faithful embedding of supported arrows. -/
def ProjectionSquare (p : X ⟶ ofProjector A) (q : Y ⟶ ofProjector B)
    (f : X ⟶ Y) (a : A ⟶ B) : Prop :=
  f ≫ q = p ≫ imageMap a

/-- Comparison on a pair of inputs, including the reindexing of the one-term sums. -/
def pairComparison (p : X ⟶ ofProjector A) (q : Y ⟶ ofProjector B) :
    X ⊠ Y ⟶ ofProjector (symmetricLaws.prod A B) :=
  (p ⊠ₘ q) ≫ (imageTensor symmetricLaws A B).hom

theorem pairComparison_id (A B : ProjectorImage bordisms partitionFunction traceFolds) :
    pairComparison symmetricLaws (𝟙 (ofProjector.{w} A)) (𝟙 (ofProjector B)) =
      (imageTensor symmetricLaws A B).hom := by
  rw [pairComparison, tensorMap_id, Category.id_comp]

namespace ProjectionSquare

variable {p : X ⟶ ofProjector A} {q : Y ⟶ ofProjector B} {r : W ⟶ ofProjector V}
  {p' : X' ⟶ ofProjector A'} {q' : Y' ⟶ ofProjector B'}
  {f : X ⟶ Y} {a : A ⟶ B}

theorem identity (p : X ⟶ ofProjector A) : ProjectionSquare p p (𝟙 X) (𝟙 A) := by
  rw [ProjectionSquare, Category.id_comp, imageMap_id, Category.comp_id]

theorem comp {g : Y ⟶ W} {b : B ⟶ V} (hf : ProjectionSquare p q f a)
    (hg : ProjectionSquare q r g b) : ProjectionSquare p r (f ≫ g) (a ≫ b) := by
  unfold ProjectionSquare at *
  rw [Category.assoc, hg, ← Category.assoc, hf, imageMap_comp, Category.assoc]

theorem inv {e : X ≅ Y} {i : A ≅ B}
    (h : ProjectionSquare p q e.hom i.hom) : ProjectionSquare q p e.inv i.inv := by
  unfold ProjectionSquare at *
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, h,
    Category.assoc, ← imageMap_comp, Iso.hom_inv_id, imageMap_id, Category.comp_id]

theorem tensor {g : X' ⟶ Y'} {b : A' ⟶ B'} (hf : ProjectionSquare p q f a)
    (hg : ProjectionSquare p' q' g b) :
    ProjectionSquare (pairComparison symmetricLaws p p') (pairComparison symmetricLaws q q')
      (f ⊠ₘ g) (symmetricLaws.tensorMap a b) := by
  unfold ProjectionSquare at *
  rw [pairComparison, pairComparison, ← Category.assoc, ← tensorMap_comp, hf, hg,
    tensorMap_comp, Category.assoc, imageTensor_natural, Category.assoc]

theorem endomorphism {X : ProjectorImage bordisms partitionFunction traceFolds} {f : ofProjector.{w} X ⟶
    ofProjector X}
    {a : X ⟶ X} (h : ProjectionSquare (𝟙 _) (𝟙 _) f a) (ha : a = 𝟙 X) :
    f = 𝟙 _ := by
  rw [ProjectionSquare, Category.comp_id, Category.id_comp, ha, imageMap_id] at h
  exact h

end ProjectionSquare
end Wormholes.TracePairingData.CBU
