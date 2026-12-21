module

public import Wormholes.BUImageDuality

/-!
# The maps of (8.9) for the image of a projector

Let X be the image of a Hilbert–Schmidt projector. Identifying its
dual with the conjugate X̄ gives coev_X and ev_X† with the indicated
orders of the two factors. In the pairing of X with X̄
the evaluation is ev_X. In the reverse order it is coev_X†.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w

private theorem transport_apply {ι : Type*} (M N T : ι → Type*)
    (f : ∀ i, M i → T i) (g : ∀ i, N i → T i) {i j : ι} (h : i = j)
    (p : M j) (b : N j) (hp : f j p = g j b) :
    f i ((congrArg M h).mpr p) = g i ((congrArg N h).mpr b) := by
  subst j
  exact hp

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {A : ProjectorImage bordisms partitionFunction traceFolds} {X Y Y' : CBU.{w} bordisms partitionFunction
    traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- coev_X : ∅ → X ⊔ X̄. -/
def barCoev (a : A.HSProjector) :
    tensorUnit spatial partitionFunction traceFolds ⟶ ofProjector.{w} A ⊠ barObject symmetricLaws unitorLaws
      (ofProjector A) := by
  rw [barObject_ofProjector symmetricLaws unitorLaws a]
  exact projectedCoev symmetricLaws a

/-- ev_X† : ∅ → X̄ ⊔ X. -/
def barEvAdjoint (a : A.HSProjector) :
    tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws (ofProjector.{w}
      A) ⊠ ofProjector A := by
  rw [barObject_ofProjector symmetricLaws unitorLaws a]
  exact projectedEvAdjoint symmetricLaws twistLaws a

private theorem transport_right_map (h : Y = Y') (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y')
    (b' : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y)
    (hb' : b' = (congrArg (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ W) h).mpr b) :
    b' ≫ (𝟙 X ⊠ₘ (eqToIso h).hom) = b := by
  subst Y'
  change b' = b at hb'
  change b' ≫ (𝟙 X ⊠ₘ 𝟙 Y) = b
  rw [tensorMap_id, Category.comp_id, hb']

private theorem transport_left_map (h : Y = Y') (b : tensorUnit spatial partitionFunction traceFolds ⟶ Y' ⊠ X)
    (b' : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ X)
    (hb' : b' = (congrArg (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ W ⊠ X) h).mpr b) :
    b' ≫ ((eqToIso h).hom ⊠ₘ 𝟙 X) = b := by
  subst Y'
  change b' = b at hb'
  change b' ≫ (𝟙 Y ⊠ₘ 𝟙 X) = b
  rw [tensorMap_id, Category.comp_id, hb']

theorem barCoev_map (a : A.HSProjector) :
    barCoev.{w} symmetricLaws unitorLaws a ≫ (𝟙 (ofProjector A) ⊠ₘ (eqToIso (barObject_ofProjector
      symmetricLaws unitorLaws a)).hom) =
      projectedCoev symmetricLaws a := by
  exact transport_right_map symmetricLaws (X := ofProjector.{w} A)
    (Y := barObject symmetricLaws unitorLaws (ofProjector.{w} A)) (Y' := ofProjector.{w}
      (symmetricLaws.dualObj a))
    (barObject_ofProjector.{w} symmetricLaws unitorLaws a) (projectedCoev.{w} symmetricLaws a)
      (barCoev.{w} symmetricLaws unitorLaws a) rfl

theorem barEvAdjoint_map (a : A.HSProjector) :
    barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws a ≫ ((eqToIso (barObject_ofProjector symmetricLaws
      unitorLaws a)).hom ⊠ₘ 𝟙 (ofProjector A)) =
      projectedEvAdjoint symmetricLaws twistLaws a := by
  exact transport_left_map symmetricLaws (X := ofProjector.{w} A)
    (Y := barObject symmetricLaws unitorLaws (ofProjector.{w} A)) (Y' := ofProjector.{w}
      (symmetricLaws.dualObj a))
    (barObject_ofProjector.{w} symmetricLaws unitorLaws a) (projectedEvAdjoint.{w} symmetricLaws twistLaws a)
      (barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws a) rfl

theorem imageBarPair_coev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (imageBarPair.{w} symmetricLaws C unitorLaws twistLaws a).coevaluation' =
      barCoev symmetricLaws unitorLaws a := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  exact transport_apply (fun W => ExactPairing (ofProjector A) W)
    (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ ofProjector A ⊠ W)
    (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ ofProjector A ⊠ W)
    (fun _ p => p.coevaluation') (fun _ b => b) (barObject_ofProjector.{w} symmetricLaws unitorLaws a)
    (imageRightPair symmetricLaws C unitorLaws twistLaws a) (projectedCoev symmetricLaws a)
      (imageRightPair_coev symmetricLaws C unitorLaws twistLaws a)

theorem imageBarPair_ev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (imageBarPair.{w} symmetricLaws C unitorLaws twistLaws a).evaluation' =
      dagger (barEvAdjoint symmetricLaws unitorLaws twistLaws a) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  exact transport_apply (fun W => ExactPairing (ofProjector A) W)
    (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ W ⊠ ofProjector A)
    (fun W => W ⊠ ofProjector A ⟶ tensorUnit spatial partitionFunction traceFolds)
    (fun _ p => p.evaluation') (fun _ b => dagger b) (barObject_ofProjector.{w} symmetricLaws unitorLaws a)
    (imageRightPair symmetricLaws C unitorLaws twistLaws a) (projectedEvAdjoint symmetricLaws twistLaws a)
      (imageRightPair_ev symmetricLaws C unitorLaws twistLaws a)

theorem barProjectionPair_coev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (barProjectionPair.{w} symmetricLaws C unitorLaws twistLaws a).coevaluation' =
      barEvAdjoint symmetricLaws unitorLaws twistLaws a := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  exact transport_apply (fun W => ExactPairing W (ofProjector A))
    (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ W ⊠ ofProjector A)
    (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ W ⊠ ofProjector A)
    (fun _ p => p.coevaluation') (fun _ b => b) (barObject_ofProjector.{w} symmetricLaws unitorLaws a)
    (imageLeftPair symmetricLaws C unitorLaws twistLaws a) (projectedEvAdjoint symmetricLaws twistLaws a)
      (imageLeftPair_coev symmetricLaws C unitorLaws twistLaws a)

theorem barProjectionPair_ev (a : A.HSProjector) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
    (barProjectionPair.{w} symmetricLaws C unitorLaws twistLaws a).evaluation' =
      dagger (barCoev symmetricLaws unitorLaws a) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := monoidal symmetricLaws C unitorLaws
  exact transport_apply (fun W => ExactPairing W (ofProjector A))
    (fun W => tensorUnit spatial partitionFunction traceFolds ⟶ ofProjector A ⊠ W)
    (fun W => ofProjector A ⊠ W ⟶ tensorUnit spatial partitionFunction traceFolds)
    (fun _ p => p.evaluation') (fun _ b => dagger b) (barObject_ofProjector.{w} symmetricLaws unitorLaws a)
    (imageLeftPair symmetricLaws C unitorLaws twistLaws a) (projectedCoev symmetricLaws a)
      (imageLeftPair_ev symmetricLaws C unitorLaws twistLaws a)

end Wormholes.TracePairingData.CBU
