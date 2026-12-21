module

public import Wormholes.BUFiniteCoevNaturality
public import Wormholes.BUBarEquivalence
public import Wormholes.BUFiniteDimensional

/-!
# Coevaluation of the conjugate object

In ev_X† : ∅ → X̄ ⊔ X, identify the second factor with X̄̄.
For a projector image the result is coev_{X̄}.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 60000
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

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws

local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "evAdjoint" => finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws

private theorem transport_double (e : Y ≅ W) (i : conjugateObj W ≅ W')
    (j : X ⟶ conjugateObj Y) (d : X ⟶ W')
    (hy : IsFiniteDimensional cylinders Y) (hw : IsFiniteDimensional cylinders W)
    (c : 𝕀 ⟶ Y ⊠ X) (p : 𝕀 ⟶ W ⊠ X) (q : 𝕀 ⟶ W ⊠ W')
    (hu : e.inv = dagger e.hom)
    (hc : c ≫ (e.hom ⊠ₘ 𝟙 X) = p)
    (hq : coev hw ≫ (𝟙 W ⊠ₘ i.hom) = q)
    (hd : j ≫ conjugateMap e.hom ≫ i.hom = d)
    (he : p ≫ (𝟙 W ⊠ₘ d) = q) :
    c ≫ (𝟙 Y ⊠ₘ j) = coev hy := by
  have h : (c ≫ (𝟙 Y ⊠ₘ j)) ≫ (e.hom ⊠ₘ (conjugateMap e.hom ≫ i.hom)) =
      coev hy ≫ (e.hom ⊠ₘ (conjugateMap e.hom ≫ i.hom)) := by
    rw [Category.assoc, ← tensorMap_comp, Category.id_comp, hd, finiteCoev_transport symmetricLaws
      boundaryGeometry.unitorLaws hy hw e hu,
      Category.assoc, ← tensorMap_comp, Iso.inv_hom_id, ← Category.assoc, ← barMap_comp,
      Iso.inv_hom_id, barMap_id, Category.id_comp, hq, ← he, ← hc, Category.assoc,
      ← tensorMap_comp, Category.comp_id, Category.id_comp]
  have k := congrArg (fun f : 𝕀 ⟶ W ⊠ W' => f ≫ (e.inv ⊠ₘ (i.inv ≫ conjugateMap e.inv))) h
  simpa only [Category.assoc, ← tensorMap_comp, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    ← barMap_comp, barMap_id, tensorMap_id, Category.comp_id] using k

theorem finiteCoev_double_of_image (a : A.HSProjector)
    (ha : IsFiniteDimensional cylinders (ofProjector.{w} A))
    (d : A ⟶ symmetricLaws.dualObj (symmetricLaws.dualHSProjector a))
    (hd : daggerComparison (ofProjector.{w} A) ≫ conjugateMap (imageBarIso symmetricLaws
      boundaryGeometry.unitorLaws a).hom ≫
      (imageBarIso symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.dualHSProjector a)).hom = imageMap d)
    (hc : symmetricLaws.evAdjoint a boundaryGeometry.twistLaws ≫ symmetricLaws.tensorMap (𝟙
      (symmetricLaws.dualObj a)) d =
      symmetricLaws.coev (symmetricLaws.dualHSProjector a)) :
    evAdjoint ha ≫ (𝟙 _ ⊠ₘ daggerComparison (ofProjector A)) = coev (ha.bar symmetricLaws boundaryGeometry) := by
  have hb : IsFiniteDimensional cylinders (ofProjector.{w} (symmetricLaws.dualObj a)) := by
    rw [IsFiniteDimensional, dimension_of_hsProjector cylinders (symmetricLaws.dualHSProjector a)]
    exact ENNReal.ofReal_ne_top
  refine transport_double symmetricLaws boundaryGeometry (imageBarIso symmetricLaws boundaryGeometry.unitorLaws
    a)
    (imageBarIso symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.dualHSProjector a)) _ (imageMap d)
    (ha.bar symmetricLaws boundaryGeometry) hb _ (projectedEvAdjoint symmetricLaws boundaryGeometry.twistLaws
      a) (projectedCoev symmetricLaws (symmetricLaws.dualHSProjector a))
    (imageBarIso_unitary symmetricLaws boundaryGeometry.unitorLaws a) ?_ ?_ hd ?_
  · rw [finiteEvAdjoint_geometric symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws a]
    exact barEvAdjoint_map symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws a
  · rw [finiteCoev_geometric symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.dualHSProjector a)]
    exact barCoev_map symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.dualHSProjector a)
  · rw [projectedEvAdjoint, projectedCoev, ← imageMap_id, ← projectedState_tensorMap, hc]

end Wormholes.TracePairingData.CBU
