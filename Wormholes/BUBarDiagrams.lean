module

public import Wormholes.BUBarTestSources
public import Wormholes.BUFiniteBarUnit
public import Wormholes.BUFiniteBarCoherence

/-!
# The geometric tensor comparison satisfies the coherence tests

The comparison on pairs is the boundary identification for a disjoint union.
The comparison at the unit comes from the chosen finite dual. All
four tests reduce to the computed maps of finite ordered conjugation.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 32000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

local notation "𝕋" => tensorPresentation symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
local notation "𝔅" => barFunctor symmetricLaws boundaryGeometry.unitorLaws
local notation "𝔍" => IsFiniteDimensional cylinders

variable (h : boundaryGeometry.ConjugationLaws symmetricLaws.glue.conj) (b : h.KetLaws)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
  (fun f g => h.monoidal f g)

attribute [local irreducible] barTensorIso barUnitIso geometricBarComponent

private structure BarInputs {K : Type*} [Category* K] (J : K → Prop)
    (t : K → K → K) (p : ∀ {A B C D : K}, (A ⟶ B) → (C ⟶ D) → (t A C ⟶ t B D))
    (I : K) (l : ∀ X, X ≅ t I X) (r : ∀ X, X ≅ t X I)
    (a : ∀ X Y V, t (t X Y) V ≅ t X (t Y V)) (s : ∀ X Y, t X Y ≅ t Y X)
    (B : K → K) (M : ∀ {X Y : K}, (X ⟶ Y) → (B X ⟶ B Y))
    (u : I ≅ B I) (m : ∀ X Y, t (B X) (B Y) ≅ B (t X Y)) : Prop where
  natural : ∀ {A C X Y} (f : A ⟶ X) (g : C ⟶ Y),
    p (M f) (M g) ≫ (m X Y).hom = (m A C).hom ≫ M (p f g)
  left : ∀ {X}, J X → (l (B X)).inv =
    p u.hom (𝟙 (B X)) ≫ (m I X).hom ≫ M (l X).inv
  right : ∀ {X}, J X → (r (B X)).inv =
    p (𝟙 (B X)) u.hom ≫ (m X I).hom ≫ M (r X).inv
  assoc : ∀ {X Y V}, J X → J Y → J V →
    p (m X Y).hom (𝟙 (B V)) ≫ (m (t X Y) V).hom ≫ M (a X Y V).hom =
      (a (B X) (B Y) (B V)).hom ≫ p (𝟙 (B X)) (m Y V).hom ≫ (m X (t Y V)).hom
  swap : ∀ {X Y}, J X → J Y → (m X Y).hom ≫ M (s X Y).hom =
    (s (B X) (B Y)).hom ≫ (m Y X).hom

private theorem build_diagrams {K : Type*} [Category* K] (T : TensorPresentation K)
    (J : K → Prop) (endofunctor : K ⥤ K) (u : T.one ≅ endofunctor.obj T.one)
    (m : ∀ X Y, T.obj (endofunctor.obj X) (endofunctor.obj Y) ≅ endofunctor.obj (T.obj X Y))
    (h : BarInputs J T.obj (@T.map) T.one T.left T.right T.assoc T.swap
      endofunctor.obj (@endofunctor.map) u m) : T.BarDiagrams J endofunctor u m :=
  ⟨h.natural, h.left, h.right, h.assoc, h.swap⟩

include b in
private theorem barInputs_of_ketLaws (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    BarInputs (𝔍 : CBU.{w} bordisms partitionFunction traceFolds → Prop)
      (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue)
      (@tensorMap _ _ _ _ _ reflection bordisms partitionFunction traceFolds disjointUnion
        symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue)
      (tensorUnit spatial partitionFunction traceFolds) (insertL symmetricLaws boundaryGeometry.unitorLaws)
        (insertR symmetricLaws boundaryGeometry.unitorLaws)
      (tensorAssoc symmetricLaws) (tensorSwap symmetricLaws) conjugateObj
      (@barMap _ _ _ _ _ reflection bordisms spatial disjointUnion cylinders kets boundaryOps symmetricLaws
        boundaryGeometry.unitorLaws partitionFunction traceFolds) (barUnitIso symmetricLaws boundaryGeometry
        partitionFunction traceFolds) Φ where
  natural f g := barTensorIso_natural symmetricLaws boundaryGeometry.unitorLaws h.conjugationTensorator
    (fun x y => h.monoidal x y) f g
  left ha := finite_bar_left_raw symmetricLaws boundaryGeometry h.conjugationTensorator (fun x y =>
    h.monoidal x y) ha
    (finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h b)
  right ha := finite_bar_right_raw symmetricLaws boundaryGeometry h.conjugationTensorator (fun x y =>
    h.monoidal x y) ha
    (finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h b)
  assoc ha hb hv := finite_bar_assoc_raw symmetricLaws boundaryGeometry h.conjugationTensorator (fun x y =>
    h.monoidal x y) ha hb hv
    (finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h b)
  swap ha hb := finite_bar_swap_raw symmetricLaws boundaryGeometry h.conjugationTensorator (fun x y =>
    h.monoidal x y) ha hb
    (finiteOrderedBar_of_ketLaws symmetricLaws boundaryGeometry h b)

include b in
theorem barDiagrams_of_ketLaws (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    (𝕋).BarDiagrams (𝔍 : CBU.{w} bordisms partitionFunction traceFolds → Prop) 𝔅 (barUnitIso symmetricLaws
      boundaryGeometry partitionFunction traceFolds) Φ :=
  build_diagrams 𝕋 𝔍 𝔅 (barUnitIso symmetricLaws boundaryGeometry partitionFunction traceFolds) Φ
    (barInputs_of_ketLaws symmetricLaws boundaryGeometry h b partitionFunction traceFolds)

end Wormholes.TracePairingData.CBU
