module

public import Wormholes.BUImageSquareOps
public import Wormholes.BUNestedPreparation
public import Wormholes.BUKetPair

/-!
# Transport of nested preparations to projection images

The symmetry carries the second leg past the entire inner preparation.
The projection comparisons intertwine each of the five structural maps
in this reordering. Together with the comparison at the empty boundary
this identifies the nested preparation with the projected geometric one.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 44000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V W : ProjectorImage bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds

attribute [local irreducible] CBU.instCategory tensor tensorMap

private def nestLegs (X Y L M : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⊠ Y) ⊠ L ⊠ M ⟶ (X ⊠ L) ⊠ M ⊠ Y :=
  (tensorAssoc symmetricLaws X Y (L ⊠ M)).hom ≫ (𝟙 X ⊠ₘ (tensorSwap symmetricLaws Y (L ⊠ M)).hom) ≫
    (tensorAssoc symmetricLaws X (L ⊠ M) Y).inv ≫ ((tensorAssoc symmetricLaws X L M).inv ⊠ₘ 𝟙 Y) ≫
    (tensorAssoc symmetricLaws (X ⊠ L) M Y).hom

private theorem prepare_nest {K : Type*} [Category* K] (T : TensorPresentation K)
    (X Y L M : K) {N : K} (f : T.one ⟶ T.obj X Y) (g : T.one ⟶ T.obj L M)
    (p : T.obj (T.obj X L) (T.obj M Y) ⟶ N) :
    @tensorPreparation K _ T.monoidal X Y L M f g ≫ p =
      ((T.right T.one).hom ≫ T.map f g ≫ (T.assoc X Y (T.obj L M)).hom ≫
        T.map (𝟙 X) (T.swap Y (T.obj L M)).hom ≫ (T.assoc X (T.obj L M) Y).inv ≫
        T.map (T.assoc X L M).inv (𝟙 Y) ≫ (T.assoc (T.obj X L) M Y).hom) ≫ p := by
  have h := @tensorPreparation_reorder K _ T.monoidal T.symmetric X Y L M f g
  exact congrArg (fun z => z ≫ p) h

private theorem nest_square (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) (w' : W.HSProjector) :
    ProjectionSquare
      (pairComparison symmetricLaws (imageTensor.{w} symmetricLaws A B).hom (imageTensor symmetricLaws V W).hom)
      (pairComparison symmetricLaws (imageTensor symmetricLaws A V).hom (imageTensor symmetricLaws W B).hom)
      (nestLegs symmetricLaws (ofProjector A) (ofProjector B) (ofProjector V) (ofProjector W))
      (symmetricLaws.nestMap a b v w') := by
  have s₁ := ProjectionSquare.assoc symmetricLaws a b (symmetricLaws.prodHSProjector v w')
    (𝟙 (ofProjector.{w} A)) (𝟙 (ofProjector B)) (imageTensor symmetricLaws V W).hom
  rw [pairComparison_id] at s₁
  have s₂ := ProjectionSquare.tensor symmetricLaws (ProjectionSquare.identity (𝟙 (ofProjector.{w} A)))
    (ProjectionSquare.swap symmetricLaws b (symmetricLaws.prodHSProjector v w') (𝟙 (ofProjector B))
      (imageTensor symmetricLaws V W).hom)
  have s₃ := (ProjectionSquare.assoc symmetricLaws a (symmetricLaws.prodHSProjector v w') b
    (𝟙 (ofProjector.{w} A)) (imageTensor symmetricLaws V W).hom (𝟙 (ofProjector B))).inv
  have s₄ := ProjectionSquare.tensor symmetricLaws (projection_assoc.{w} symmetricLaws a v w').inv
    (ProjectionSquare.identity (𝟙 (ofProjector B)))
  have s₅ := ProjectionSquare.assoc symmetricLaws (symmetricLaws.prodHSProjector a v) w' b
    (imageTensor.{w} symmetricLaws A V).hom (𝟙 (ofProjector W)) (𝟙 (ofProjector B))
  rw [pairComparison_id] at s₅
  exact s₁.comp (s₂.comp (s₃.comp (s₄.comp s₅)))

private theorem projectedState_nested_raw
    (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) (w' : W.HSProjector)
    (f : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod A B)
    (g : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod V W) :
    ((insertR symmetricLaws boundaryGeometry.unitorLaws 𝕀).hom ≫
      (projectedState.{w} symmetricLaws f ⊠ₘ projectedState symmetricLaws g) ≫
        nestLegs symmetricLaws (ofProjector A) (ofProjector B) (ofProjector V) (ofProjector W)) ≫
      ((imageTensor symmetricLaws A V).hom ⊠ₘ (imageTensor symmetricLaws W B).hom) =
      projectedState symmetricLaws (symmetricLaws.nestedState boundaryGeometry.unitorLaws a b v w' f g) := by
  have i := ProjectionSquare.insertR symmetricLaws boundaryGeometry.unitorLaws
    (BoundaryOps.SymmetricLaws.emptyRep partitionFunction traceFolds spatial)
      (imageUnit.{w} spatial partitionFunction traceFolds).hom
  have s := ProjectionSquare.tensor symmetricLaws (state_square.{w} symmetricLaws f)
    (state_square symmetricLaws g)
  have t := i.comp (s.comp (nest_square symmetricLaws a b v w'))
  apply (cancel_mono (imageTensor symmetricLaws (symmetricLaws.prod A V) (symmetricLaws.prod W B)).hom).mp
  rw [Category.assoc, projectedState_map]
  exact t

/-- The nested preparation of projected states agrees with geometric nesting
after comparing the outer and inner pairs of output legs. -/
theorem projectedState_nested (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) (w' : W.HSProjector)
    (f : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod A B)
    (g : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod V W) :
    @tensorPreparation _ _ 𝕄 (ofProjector.{w} A) (ofProjector B) (ofProjector V)
        (ofProjector W) (projectedState symmetricLaws f) (projectedState symmetricLaws g) ≫
      ((imageTensor symmetricLaws A V).hom ⊠ₘ (imageTensor symmetricLaws W B).hom) =
      projectedState symmetricLaws (symmetricLaws.nestedState boundaryGeometry.unitorLaws a b v w' f g) := by
  exact (prepare_nest (tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws)
    (ofProjector.{w} A) (ofProjector B) (ofProjector V) (ofProjector W)
    (projectedState symmetricLaws f) (projectedState symmetricLaws g)
    ((imageTensor symmetricLaws A V).hom ⊠ₘ (imageTensor symmetricLaws W B).hom)).trans
    (projectedState_nested_raw symmetricLaws boundaryGeometry a b v w' f g)

end Wormholes.TracePairingData.CBU
