module

public import Wormholes.BUCylinderFold
public import Wormholes.BUProjectorImageDuality
public import Wormholes.BUImageBarMap
public import Wormholes.BUCoevConvergence

/-!
# Limits of the cylinder kets in X ⊔ X̄ and X̄ ⊔ X

Take X to be the image of a Hilbert–Schmidt projector. Restrict
the cylinder ket to X and identify the second factor with X̄.
This family converges in norm to coev_X. Applying the symmetry
with the twist gives a family converging to ev_X†.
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
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

open Filter
open scoped Topology

def coevaluationCylinder (a : A.HSProjector) (s : ℝ) :
    tensorUnit spatial partitionFunction traceFolds ⟶ ofProjector.{w} A ⊠ barObject symmetricLaws unitorLaws
      (ofProjector A) :=
  projectedState symmetricLaws (cylinderKetMorphism symmetricLaws a s) ≫
    (𝟙 (ofProjector A) ⊠ₘ (imageBarIso symmetricLaws unitorLaws a).inv)

def evaluationAdjointCylinder (a : A.HSProjector) (s : ℝ) :
    tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws (ofProjector.{w}
      A) ⊠ ofProjector A :=
  projectedState symmetricLaws (cylinderKetMorphism symmetricLaws a s ≫ symmetricLaws.twistedSwap a
    (symmetricLaws.dualHSProjector a) twistLaws) ≫
    ((imageBarIso symmetricLaws unitorLaws a).inv ⊠ₘ 𝟙 (ofProjector A))

theorem coevaluationCylinder_eq (a : A.HSProjector) (s : ℝ) :
    coevaluationCylinder.{w} symmetricLaws unitorLaws a s =
      barCoev symmetricLaws unitorLaws a ≫ (imageMap (cylinderEnd cylinders A s) ⊠ₘ 𝟙 _) := by
  have ha : barCoev.{w} symmetricLaws unitorLaws a ≫ (𝟙 (ofProjector A) ⊠ₘ (imageBarIso symmetricLaws
    unitorLaws a).hom) =
      projectedCoev symmetricLaws a := barCoev_map symmetricLaws unitorLaws a
  rw [coevaluationCylinder, projectedCoevCylinder_eq, ← ha]
  simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id, Iso.hom_inv_id]

theorem evaluationAdjointCylinder_eq (a : A.HSProjector) (s : ℝ) :
    evaluationAdjointCylinder.{w} symmetricLaws unitorLaws twistLaws a s =
      barEvAdjoint symmetricLaws unitorLaws twistLaws a ≫ (𝟙 _ ⊠ₘ imageMap (cylinderEnd cylinders A s)) := by
  have ha : barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws a ≫
    ((imageBarIso symmetricLaws unitorLaws a).hom ⊠ₘ 𝟙 (ofProjector A)) =
      projectedEvAdjoint symmetricLaws twistLaws a := barEvAdjoint_map symmetricLaws unitorLaws twistLaws a
  rw [evaluationAdjointCylinder, projectedEvAdjointCylinder_eq, ← ha]
  simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id, Iso.hom_inv_id]

theorem coevaluationCylinder_tendsto (a : A.HSProjector) :
    Tendsto (coevaluationCylinder.{w} symmetricLaws unitorLaws a) (𝓝[>] 0)
      (𝓝 (barCoev symmetricLaws unitorLaws a)) :=
  (coev_tensor_tendsto symmetricLaws (barCoev.{w} symmetricLaws unitorLaws a)
    (cylinderEnd_tendsto cylinders a)).congr'
    (Eventually.of_forall fun s => (coevaluationCylinder_eq symmetricLaws unitorLaws a s).symm)

theorem evaluationAdjointCylinder_tendsto (a : A.HSProjector) :
    Tendsto (evaluationAdjointCylinder.{w} symmetricLaws unitorLaws twistLaws a) (𝓝[>] 0)
      (𝓝 (barEvAdjoint symmetricLaws unitorLaws twistLaws a)) :=
  (evAdjoint_tensor_tendsto symmetricLaws (barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws a)
    (cylinderEnd_tendsto cylinders a)).congr'
    (Eventually.of_forall fun s => (evaluationAdjointCylinder_eq symmetricLaws unitorLaws twistLaws a s).symm)

end Wormholes.TracePairingData.CBU
