module

public import Wormholes.BUFinitePairing
public import Wormholes.BUCoevSum
public import Wormholes.BUEvAdjointSum
public import Wormholes.BUProjectorImageDuality

/-!
# Evaluation and coevaluation on a finite direct sum

Use a decomposition of X into simple objects and the conjugate
decomposition of X̄. The pairing of X with X̄ has maps coev_X, ev_X
from (8.9). In the reverse order the maps are ev_X†, coev_X†.
We compute all four by summing over the inclusions of the summands.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.SectorResolution

set_option maxHeartbeats 75000
set_option synthInstance.maxHeartbeats 60000

section

-- First identify the two maps before specializing the tensor presentation.
-- This keeps the finite-sum argument independent of the representation of arrows.
variable {K : Type*} [Category K] (T : TensorPresentation K) {L M : K}

private def CoevMap (L M : K) (p : @ExactPairing K _ T.monoidal L M)
    (c : T.one ⟶ T.obj L M) : Prop :=
  p.coevaluation' = c

private def EvMap (L M : K) (p : @ExactPairing K _ T.monoidal L M)
    (e : T.obj M L ⟶ T.one) : Prop :=
  p.evaluation' = e

variable [Preadditive K] (v : @MonoidalPreadditive K _ _ T.monoidal)
  {ι : Type*} [Fintype ι] {A B : ι → K}
  (a : ∀ i, A i ⟶ L) (a' : ∀ i, L ⟶ A i) (b : ∀ i, B i ⟶ M) (b' : ∀ i, M ⟶ B i)
  (ha : ∀ i, a i ≫ a' i = 𝟙 (A i)) (ha' : ∀ i j, i ≠ j → a i ≫ a' j = 0)
  (hA : ∑ i, (a' i ≫ a i) = 𝟙 L)
  (hb : ∀ i, b i ≫ b' i = 𝟙 (B i)) (hb' : ∀ i j, i ≠ j → b i ≫ b' j = 0)
  (hB : ∑ i, (b' i ≫ b i) = 𝟙 M)
  (p : ∀ i, @ExactPairing K _ T.monoidal (A i) (B i))

private theorem sumCoevMap (c : ∀ i, T.one ⟶ T.obj (A i) (B i))
    (h : ∀ i, CoevMap T (A i) (B i) (p i) (c i)) :
    letI : MonoidalCategory K := T.monoidal
    letI : MonoidalPreadditive K := v
    CoevMap T L M (finiteSumPairing p a a' b b' ha ha' hA hb hb' hB)
      (∑ i, c i ≫ T.map (a i) (b i)) := by
  let : MonoidalCategory K := T.monoidal
  let : MonoidalPreadditive K := v
  unfold CoevMap
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => z ≫ T.map (a i) (b i)) (h i)

private theorem sumEvMap (e : ∀ i, T.obj (B i) (A i) ⟶ T.one)
    (h : ∀ i, EvMap T (A i) (B i) (p i) (e i)) :
    letI : MonoidalCategory K := T.monoidal
    letI : MonoidalPreadditive K := v
    EvMap T L M (finiteSumPairing p a a' b b' ha ha' hA hb hb' hB)
      (∑ i, T.map (b' i) (a' i) ≫ e i) := by
  let : MonoidalCategory K := T.monoidal
  let : MonoidalPreadditive K := v
  unfold EvMap
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun z => T.map (b' i) (a' i) ≫ z) (h i)

end

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (d : SectorResolution X) [Fintype d.occurrences]

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem dagger_sum {ι : Type*} [Fintype ι] (f : ι → (X ⟶ Y)) :
    dagger (∑ i, f i) = ∑ i, dagger (f i) :=
  map_sum (daggerEquiv X Y) f Finset.univ

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

-- Keep the category operations abstract while comparing the monoidal
-- notation with the concrete pairing maps on supported operators.
attribute [local irreducible] CBU.instCategory tensorMap barMap dagger CBU.instPreadditive

private theorem concreteCoev {ι : Type*} [Fintype ι] {A B : ι → CBU.{w} bordisms partitionFunction traceFolds}
    (a : ∀ i, A i ⟶ X) (b : ∀ i, B i ⟶ Y)
    (ha : ∀ i, a i ≫ dagger (a i) = 𝟙 (A i))
    (ha' : ∀ i j, i ≠ j → a i ≫ dagger (a j) = 0)
    (hA : ∑ i, dagger (a i) ≫ a i = 𝟙 X)
    (hb : ∀ i, b i ≫ dagger (b i) = 𝟙 (B i))
    (hb' : ∀ i j, i ≠ j → b i ≫ dagger (b j) = 0)
    (hB : ∑ i, dagger (b i) ≫ b i = 𝟙 Y)
    (p : ∀ i, @ExactPairing _ _ (monoidal symmetricLaws C unitorLaws) (A i) (B i))
    (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶ A i ⊠ B i)
    (h : ∀ i, CoevMap (tensorPresentation symmetricLaws C unitorLaws) (A i) (B i) (p i) (c i)) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidalPreadditive symmetricLaws C unitorLaws
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) X Y (finiteSumPairing p a (fun i => dagger (a i))
      b (fun i => dagger (b i)) ha ha' hA hb hb' hB)
      (∑ i, c i ≫ (a i ⊠ₘ b i)) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  let : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidalPreadditive symmetricLaws C unitorLaws
  exact sumCoevMap (tensorPresentation symmetricLaws C unitorLaws) (monoidalPreadditive symmetricLaws C
    unitorLaws)
    a (fun i => dagger (a i)) b (fun i => dagger (b i)) ha ha' hA hb hb' hB p c h

private theorem concreteEv {ι : Type*} [Fintype ι] {A B : ι → CBU.{w} bordisms partitionFunction traceFolds}
    (a : ∀ i, A i ⟶ X) (b : ∀ i, B i ⟶ Y)
    (ha : ∀ i, a i ≫ dagger (a i) = 𝟙 (A i))
    (ha' : ∀ i j, i ≠ j → a i ≫ dagger (a j) = 0)
    (hA : ∑ i, dagger (a i) ≫ a i = 𝟙 X)
    (hb : ∀ i, b i ≫ dagger (b i) = 𝟙 (B i))
    (hb' : ∀ i j, i ≠ j → b i ≫ dagger (b j) = 0)
    (hB : ∑ i, dagger (b i) ≫ b i = 𝟙 Y)
    (p : ∀ i, @ExactPairing _ _ (monoidal symmetricLaws C unitorLaws) (A i) (B i))
    (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶ B i ⊠ A i)
    (h : ∀ i, EvMap (tensorPresentation symmetricLaws C unitorLaws) (A i) (B i) (p i) (dagger (c i))) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidalPreadditive symmetricLaws C unitorLaws
    EvMap (tensorPresentation symmetricLaws C unitorLaws) X Y (finiteSumPairing p a (fun i => dagger (a i))
      b (fun i => dagger (b i)) ha ha' hA hb hb' hB)
      (dagger (∑ i, c i ≫ (b i ⊠ₘ a i))) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  let : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidalPreadditive symmetricLaws C unitorLaws
  have he := sumEvMap (tensorPresentation symmetricLaws C unitorLaws) (monoidalPreadditive symmetricLaws C
    unitorLaws)
    a (fun i => dagger (a i)) b (fun i => dagger (b i)) ha ha' hA hb hb' hB p (fun i => dagger (c i)) h
  unfold EvMap at he
  refine he.trans ?_
  rw [dagger_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (congrArg (fun z => z ≫ dagger (c i))
    (tensorMap_dagger symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue (b i)
      (a i))).trans
      (dagger_comp (c i) (b i ⊠ₘ a i)).symm

-- Each occurrence is kept separate, including repeated copies of the same sector.
private def As : d.occurrences → CBU.{w} bordisms partitionFunction traceFolds := fun i => ofProjector i.val.obj

private def Bs : d.occurrences → CBU.{w} bordisms partitionFunction traceFolds :=
  fun i => barObject symmetricLaws unitorLaws (ofProjector i.val.obj)

private def asIn : ∀ i, As d i ⟶ X := fun i => i.val.inclusion

private def bsIn : ∀ i, Bs symmetricLaws unitorLaws d i ⟶ barObject symmetricLaws unitorLaws X := fun i =>
    barMap symmetricLaws unitorLaws i.val.inclusion

omit [Fintype d.occurrences] in
private theorem aiso (i : d.occurrences) : asIn d i ≫ dagger (asIn d i) = 𝟙 (As d i) :=
  i.val.isometry

omit [Fintype d.occurrences] in
private theorem biso (i : d.occurrences) :
    bsIn symmetricLaws unitorLaws d i ≫ dagger (bsIn symmetricLaws unitorLaws d i) =
      𝟙 (Bs symmetricLaws unitorLaws d i) :=
  d.bar_isometry symmetricLaws unitorLaws i

omit [Fintype d.occurrences] in
private theorem aortho (i j : d.occurrences) (h : i ≠ j) :
    asIn d i ≫ dagger (asIn d j) = 0 :=
  d.orthogonal i.property j.property (fun e => h (Subtype.ext e))

omit [Fintype d.occurrences] in
private theorem bortho (i j : d.occurrences) (h : i ≠ j) :
    bsIn symmetricLaws unitorLaws d i ≫ dagger (bsIn symmetricLaws unitorLaws d j) = 0 :=
  d.bar_orthogonal symmetricLaws unitorLaws h

private theorem asum : ∑ i, dagger (asIn d i) ≫ asIn d i = 𝟙 X := d.sum_id

private theorem bsum : ∑ i, dagger (bsIn symmetricLaws unitorLaws d i) ≫ bsIn symmetricLaws unitorLaws d i =
    𝟙 (barObject symmetricLaws unitorLaws X) :=
  d.sum_bar_id symmetricLaws unitorLaws

private theorem geometric_right_coev {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) :
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) (ofProjector.{w} A)
      (barObject symmetricLaws unitorLaws (ofProjector A))
      (imageBarPair symmetricLaws C unitorLaws twistLaws a) (barCoev symmetricLaws unitorLaws a) :=
  imageBarPair_coev symmetricLaws C unitorLaws twistLaws a

private theorem geometric_right_ev {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) :
    EvMap (tensorPresentation symmetricLaws C unitorLaws) (ofProjector.{w} A)
      (barObject symmetricLaws unitorLaws (ofProjector A))
      (imageBarPair symmetricLaws C unitorLaws twistLaws a) (dagger (barEvAdjoint symmetricLaws unitorLaws
        twistLaws a)) :=
  imageBarPair_ev symmetricLaws C unitorLaws twistLaws a

@[instance_reducible] private def rhsPair :
    ∀ i, @ExactPairing _ _ (monoidal symmetricLaws C unitorLaws) (As d i) (Bs symmetricLaws unitorLaws d i) :=
  fun i => imageBarPair symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal)

private def rhsCoev :
    ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶ As d i ⊠ Bs symmetricLaws unitorLaws d i :=
  fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector cylinders i.val.minimal)

private theorem rhsCoevSum
    (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶ As d i ⊠ Bs symmetricLaws unitorLaws d i) :
    (∑ i, c i ≫ (asIn d i ⊠ₘ bsIn symmetricLaws unitorLaws d i)) = d.coevSum symmetricLaws unitorLaws c := by
  unfold coevSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private theorem geometric_left_coev {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) :
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws
      (ofProjector.{w} A)) (ofProjector A)
      (barProjectionPair symmetricLaws C unitorLaws twistLaws a) (barEvAdjoint symmetricLaws unitorLaws
        twistLaws a) :=
  barProjectionPair_coev symmetricLaws C unitorLaws twistLaws a

private theorem geometric_left_ev {A : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) :
    EvMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws
      (ofProjector.{w} A)) (ofProjector A)
      (barProjectionPair symmetricLaws C unitorLaws twistLaws a) (dagger (barCoev symmetricLaws unitorLaws a)) :=
  barProjectionPair_ev symmetricLaws C unitorLaws twistLaws a

@[instance_reducible] private def lhsPair :
    ∀ i, @ExactPairing _ _ (monoidal symmetricLaws C unitorLaws) (Bs symmetricLaws unitorLaws d i) (As d i) :=
  fun i => barProjectionPair symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal)

private def lhsCoev :
    ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶ Bs symmetricLaws unitorLaws d i ⊠ As d i :=
  fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal)

private theorem lhsCoevSum
    (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶ Bs symmetricLaws unitorLaws d i ⊠ As d i) :
    (∑ i, c i ≫ (bsIn symmetricLaws unitorLaws d i ⊠ₘ asIn d i)) = d.evAdjointSum symmetricLaws unitorLaws
      c := by
  unfold evAdjointSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

omit [Fintype d.occurrences] in
private theorem rhsFamily :
    ∀ i, CoevMap (tensorPresentation symmetricLaws C unitorLaws) (As d i) (Bs symmetricLaws unitorLaws d i)
      (rhsPair symmetricLaws C unitorLaws twistLaws d i) (rhsCoev symmetricLaws unitorLaws d i) :=
  fun i => geometric_right_coev symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders
    i.val.minimal)

omit [Fintype d.occurrences] in
private theorem rhsEvFamily :
    ∀ i, EvMap (tensorPresentation symmetricLaws C unitorLaws) (As d i) (Bs symmetricLaws unitorLaws d i)
      (rhsPair symmetricLaws C unitorLaws twistLaws d i) (dagger (lhsCoev symmetricLaws unitorLaws twistLaws
        d i)) :=
  fun i => geometric_right_ev symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders
    i.val.minimal)

private theorem rightCoevEq :
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) X (barObject symmetricLaws unitorLaws X)
      (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (∑ i, rhsCoev symmetricLaws unitorLaws d i ≫ (asIn d i ⊠ₘ bsIn symmetricLaws unitorLaws d i)) := by
  exact concreteCoev symmetricLaws C unitorLaws
    (X := X) (Y := barObject symmetricLaws unitorLaws X) (A := As d) (B := Bs symmetricLaws unitorLaws d)
    (asIn d) (bsIn symmetricLaws unitorLaws d)
    (aiso d) (aortho d) (asum d) (biso symmetricLaws unitorLaws d) (bortho symmetricLaws unitorLaws d)
      (bsum symmetricLaws unitorLaws d)
    (rhsPair symmetricLaws C unitorLaws twistLaws d) (rhsCoev symmetricLaws unitorLaws d)
      (rhsFamily symmetricLaws C unitorLaws twistLaws d)

private theorem rightEvEq :
    EvMap (tensorPresentation symmetricLaws C unitorLaws) X (barObject symmetricLaws unitorLaws X)
      (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (dagger (∑ i, lhsCoev symmetricLaws unitorLaws twistLaws d i ≫
        (bsIn symmetricLaws unitorLaws d i ⊠ₘ asIn d i))) := by
  exact concreteEv symmetricLaws C unitorLaws
    (X := X) (Y := barObject symmetricLaws unitorLaws X) (A := As d) (B := Bs symmetricLaws unitorLaws d)
    (asIn d) (bsIn symmetricLaws unitorLaws d)
    (aiso d) (aortho d) (asum d) (biso symmetricLaws unitorLaws d) (bortho symmetricLaws unitorLaws d)
      (bsum symmetricLaws unitorLaws d)
    (rhsPair symmetricLaws C unitorLaws twistLaws d) (lhsCoev symmetricLaws unitorLaws twistLaws d)
      (rhsEvFamily symmetricLaws C unitorLaws twistLaws d)

private theorem rhsSpec (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶
    As d i ⊠ Bs symmetricLaws unitorLaws d i)
    (h : CoevMap (tensorPresentation symmetricLaws C unitorLaws) X (barObject symmetricLaws unitorLaws X)
      (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (∑ i, c i ≫ (asIn d i ⊠ₘ bsIn symmetricLaws unitorLaws d i))) :
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) X (barObject symmetricLaws unitorLaws X)
      (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (d.coevSum symmetricLaws unitorLaws c) := by
  unfold CoevMap at h
  exact h.trans (rhsCoevSum symmetricLaws unitorLaws d c)

private theorem rhsEvSpec (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶
    Bs symmetricLaws unitorLaws d i ⊠ As d i)
    (h : EvMap (tensorPresentation symmetricLaws C unitorLaws) X (barObject symmetricLaws unitorLaws X)
      (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (dagger (∑ i, c i ≫ (bsIn symmetricLaws unitorLaws d i ⊠ₘ asIn d i)))) :
    EvMap (tensorPresentation symmetricLaws C unitorLaws) X (barObject symmetricLaws unitorLaws X)
      (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (dagger (d.evAdjointSum symmetricLaws unitorLaws c)) := by
  unfold EvMap at h
  exact h.trans (congrArg dagger (lhsCoevSum symmetricLaws unitorLaws d c))

theorem rightPairing_coev :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d).coevaluation' =
      d.coevSum symmetricLaws unitorLaws (fun i => barCoev symmetricLaws unitorLaws (i.val.obj.hsProjector
        cylinders i.val.minimal)) := by
  exact rhsSpec symmetricLaws C unitorLaws twistLaws d (rhsCoev symmetricLaws unitorLaws d)
    (rightCoevEq symmetricLaws C unitorLaws twistLaws d)

theorem rightPairing_ev :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (rightPairing.{w} symmetricLaws C unitorLaws twistLaws d).evaluation' =
      dagger (d.evAdjointSum symmetricLaws unitorLaws (fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws
        (i.val.obj.hsProjector cylinders i.val.minimal))) := by
  exact rhsEvSpec symmetricLaws C unitorLaws twistLaws d (lhsCoev symmetricLaws unitorLaws twistLaws d)
    (rightEvEq symmetricLaws C unitorLaws twistLaws d)

omit [Fintype d.occurrences] in
private theorem lhsFamily :
    ∀ i, CoevMap (tensorPresentation symmetricLaws C unitorLaws) (Bs symmetricLaws unitorLaws d i) (As d i)
      (lhsPair symmetricLaws C unitorLaws twistLaws d i) (lhsCoev symmetricLaws unitorLaws twistLaws d i) :=
  fun i => geometric_left_coev symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders
    i.val.minimal)

omit [Fintype d.occurrences] in
private theorem lhsEvFamily :
    ∀ i, EvMap (tensorPresentation symmetricLaws C unitorLaws) (Bs symmetricLaws unitorLaws d i) (As d i)
      (lhsPair symmetricLaws C unitorLaws twistLaws d i) (dagger (rhsCoev symmetricLaws unitorLaws d i)) :=
  fun i => geometric_left_ev symmetricLaws C unitorLaws twistLaws (i.val.obj.hsProjector cylinders i.val.minimal)

private theorem leftCoevEq :
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws X) X
      (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (∑ i, lhsCoev symmetricLaws unitorLaws twistLaws d i ≫ (bsIn symmetricLaws unitorLaws d i ⊠ₘ asIn d
        i)) := by
  exact concreteCoev symmetricLaws C unitorLaws
    (X := barObject symmetricLaws unitorLaws X) (Y := X) (A := Bs symmetricLaws unitorLaws d) (B := As d)
    (bsIn symmetricLaws unitorLaws d) (asIn d)
    (biso symmetricLaws unitorLaws d) (bortho symmetricLaws unitorLaws d) (bsum symmetricLaws unitorLaws d)
      (aiso d) (aortho d) (asum d)
    (lhsPair symmetricLaws C unitorLaws twistLaws d) (lhsCoev symmetricLaws unitorLaws twistLaws d)
      (lhsFamily symmetricLaws C unitorLaws twistLaws d)

private theorem leftEvEq :
    EvMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws X) X
      (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (dagger (∑ i, rhsCoev symmetricLaws unitorLaws d i ≫ (asIn d i ⊠ₘ bsIn symmetricLaws unitorLaws d
        i))) := by
  exact concreteEv symmetricLaws C unitorLaws
    (X := barObject symmetricLaws unitorLaws X) (Y := X) (A := Bs symmetricLaws unitorLaws d) (B := As d)
    (bsIn symmetricLaws unitorLaws d) (asIn d)
    (biso symmetricLaws unitorLaws d) (bortho symmetricLaws unitorLaws d) (bsum symmetricLaws unitorLaws d)
      (aiso d) (aortho d) (asum d)
    (lhsPair symmetricLaws C unitorLaws twistLaws d) (rhsCoev symmetricLaws unitorLaws d)
      (lhsEvFamily symmetricLaws C unitorLaws twistLaws d)

private theorem lhsSpec (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶
    Bs symmetricLaws unitorLaws d i ⊠ As d i)
    (h : CoevMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws X) X
      (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (∑ i, c i ≫ (bsIn symmetricLaws unitorLaws d i ⊠ₘ asIn d i))) :
    CoevMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws X) X
      (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (d.evAdjointSum symmetricLaws unitorLaws c) := by
  unfold CoevMap at h
  exact h.trans (lhsCoevSum symmetricLaws unitorLaws d c)

private theorem lhsEvSpec (c : ∀ i, tensorUnit spatial partitionFunction traceFolds ⟶
    As d i ⊠ Bs symmetricLaws unitorLaws d i)
    (h : EvMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws X) X
      (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (dagger (∑ i, c i ≫ (asIn d i ⊠ₘ bsIn symmetricLaws unitorLaws d i)))) :
    EvMap (tensorPresentation symmetricLaws C unitorLaws) (barObject symmetricLaws unitorLaws X) X
      (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d)
      (dagger (d.coevSum symmetricLaws unitorLaws c)) := by
  unfold EvMap at h
  exact h.trans (congrArg dagger (rhsCoevSum symmetricLaws unitorLaws d c))

theorem leftPairing_coev :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d).coevaluation' =
      d.evAdjointSum symmetricLaws unitorLaws (fun i => barEvAdjoint symmetricLaws unitorLaws twistLaws
        (i.val.obj.hsProjector cylinders i.val.minimal)) := by
  exact lhsSpec symmetricLaws C unitorLaws twistLaws d (lhsCoev symmetricLaws unitorLaws twistLaws d)
    (leftCoevEq symmetricLaws C unitorLaws twistLaws d)

theorem leftPairing_ev :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (leftPairing.{w} symmetricLaws C unitorLaws twistLaws d).evaluation' =
      dagger (d.coevSum symmetricLaws unitorLaws (fun i => barCoev symmetricLaws unitorLaws
        (i.val.obj.hsProjector cylinders i.val.minimal))) := by
  exact lhsEvSpec symmetricLaws C unitorLaws twistLaws d (rhsCoev symmetricLaws unitorLaws d)
    (leftEvEq symmetricLaws C unitorLaws twistLaws d)

end Wormholes.TracePairingData.CBU.SectorResolution
