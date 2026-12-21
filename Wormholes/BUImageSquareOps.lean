module

public import Wormholes.BUImageConjugateEquations

/-!
# Structural comparison squares with arbitrary incoming arrows

Precompose the squares for represented projection images with the
naturality squares of the associator, symmetry and right unit insertion.
No invertibility of the incoming arrows is needed.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 40000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {A B V : ProjectorImage bordisms partitionFunction traceFolds} {X Y W X' Y' :
    CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor tensorMap

private theorem ProjectionSquare.precomp
    {p : X ⟶ ofProjector A} {q : Y ⟶ ofProjector B} {f : X ⟶ Y} {a : A ⟶ B}
    (h : ProjectionSquare p q f a) {l : X' ⟶ X} {r : Y' ⟶ Y} {g : X' ⟶ Y'}
    (e : l ≫ f = g ≫ r) : ProjectionSquare (l ≫ p) (r ≫ q) g a := by
  unfold ProjectionSquare at *
  rw [← Category.assoc, ← e, Category.assoc, h, Category.assoc]

/-- The associator square after comparing the three incoming factors. -/
theorem ProjectionSquare.assoc (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector)
    (p : X ⟶ ofProjector A) (q : Y ⟶ ofProjector B) (r : W ⟶ ofProjector V) :
    ProjectionSquare (pairComparison symmetricLaws (pairComparison symmetricLaws p q) r)
      (pairComparison symmetricLaws p (pairComparison symmetricLaws q r))
      (tensorAssoc symmetricLaws X Y W).hom (symmetricLaws.assocIso a b v).hom := by
  have h := (projection_assoc.{w} symmetricLaws a b v).precomp (tensorAssoc_natural symmetricLaws p q r)
  simpa only [pairComparison, ← Category.assoc, ← tensorMap_comp, Category.comp_id] using h

/-- The symmetry square after comparing the two incoming factors. -/
theorem ProjectionSquare.swap (a : A.HSProjector) (b : B.HSProjector)
    (p : X ⟶ ofProjector A) (q : Y ⟶ ofProjector B) :
    ProjectionSquare (pairComparison symmetricLaws p q) (pairComparison symmetricLaws q p)
      (tensorSwap symmetricLaws X Y).hom (symmetricLaws.swapIso a b).hom :=
  (projection_swap.{w} symmetricLaws a b).precomp (tensorSwap_natural symmetricLaws p q)

/-- Right unit insertion commutes with any comparison to a represented projection. -/
theorem ProjectionSquare.insertR (a : A.HSProjector) (p : X ⟶ ofProjector A) :
    ProjectionSquare p (pairComparison symmetricLaws p (imageUnit spatial partitionFunction traceFolds).hom)
      (CBU.insertR symmetricLaws unitorLaws X).hom (symmetricLaws.unitRIso a unitorLaws).hom := by
  have h := (insertR_square.{w} symmetricLaws unitorLaws a).precomp (insertR_natural symmetricLaws unitorLaws p)
  simpa only [pairComparison, ← Category.assoc, ← tensorMap_comp, Category.comp_id,
    Category.id_comp] using h

end Wormholes.TracePairingData.CBU
