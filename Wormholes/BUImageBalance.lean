module

public import Wormholes.BUImageCoevaluations
public import Wormholes.CupNaturality
public import Wormholes.SwapUnit

/-!
# Computing the trace and dimension of the image of a projector

For an endomorphism of X the contractions with coev_X and with
ev_X† agree by naturality of the twist and the symmetry. For
a simple object μ the squared norm of either map is d_μ.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' : ProjectorImage bordisms partitionFunction traceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (twistLaws : boundaryOps.TwistLaws) (x : X.HSProjector)
    (y : Y.HSProjector)

namespace BoundaryOps.SymmetricLaws

theorem twistIso_natural (f : X ⟶ Y) :
    f ≫ (symmetricLaws.twistIso y twistLaws).hom = (symmetricLaws.twistIso x twistLaws).hom ≫ f := by
  have hl := x.outKet_comp cylinders y f (𝟙 Y)
  have hr := x.outKet_comp cylinders x (𝟙 X) f
  rw [Category.comp_id, y.outKet_id cylinders] at hl
  rw [Category.id_comp, x.outKet_id cylinders] at hr
  apply x.outKet_injective
  rw [x.outKet_comp cylinders y, x.outKet_comp cylinders x,
    symmetricLaws.outKet_post y (boundaryOps.twist _) _ rfl, symmetricLaws.outKet_post x (boundaryOps.twist
      _) _ rfl,
    ← symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue traceFolds,
    ← symmetricLaws.ketBoundaryIsos.postUnitary_twist_natural_compose partitionFunction traceFolds
      twistLaws.natural, ← hl, ← hr]

theorem twistedSwap_natural (x' : X'.HSProjector) (y' : Y'.HSProjector) (f : X ⟶ X') (g : Y ⟶ Y') :
    symmetricLaws.tensorMap f g ≫ symmetricLaws.twistedSwap x' y' twistLaws =
      symmetricLaws.twistedSwap x y twistLaws ≫ symmetricLaws.tensorMap g f := by
  unfold twistedSwap tensorMap
  rw [Category.assoc, ← symmetricLaws.swapIso_natural x y x' y' f g, ← Category.assoc,
    ← Category.assoc, ← TensorData.PartialComposition.tensorHom_comp,
    ← TensorData.PartialComposition.tensorHom_comp, Category.comp_id, Category.id_comp,
    symmetricLaws.twistIso_natural twistLaws y y']

theorem coev_balance_tensor (f : X ⟶ X) (g : symmetricLaws.dualObj x ⟶ symmetricLaws.dualObj x) :
    (symmetricLaws.coev x ≫ symmetricLaws.tensorMap f g) ≫ imageDagger partitionFunction traceFolds
      (symmetricLaws.coev x) =
      (symmetricLaws.evAdjoint x twistLaws ≫ symmetricLaws.tensorMap g f) ≫ imageDagger partitionFunction
        traceFolds (symmetricLaws.evAdjoint x twistLaws) := by
  rw [evAdjoint, Category.assoc (symmetricLaws.coev x) (symmetricLaws.twistedSwap _ _ _),
    ← symmetricLaws.twistedSwap_natural twistLaws x (symmetricLaws.dualHSProjector x) x
      (symmetricLaws.dualHSProjector x),
    imageDagger_comp, ← Category.assoc (symmetricLaws.coev x) (symmetricLaws.tensorMap f g),
    Category.assoc (symmetricLaws.coev x ≫ _), ← Category.assoc (symmetricLaws.twistedSwap _ _ _),
    symmetricLaws.twistedSwap_dagger, Category.id_comp]

end BoundaryOps.SymmetricLaws

namespace CBU

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem projectedCoev_dimension (h : X.IsMinimal) :
    projectedCoev.{w} symmetricLaws x ≫ dagger (projectedCoev symmetricLaws x) =
      (X.dimension cylinders h : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) :=
  projectedState_pairing symmetricLaws (symmetricLaws.coev x) (symmetricLaws.coev x)
    (symmetricLaws.coev_dimension x h)

theorem projectedEvAdjoint_dimension (h : X.IsMinimal) :
    projectedEvAdjoint.{w} symmetricLaws twistLaws x ≫ dagger (projectedEvAdjoint symmetricLaws twistLaws x) =
      (X.dimension cylinders h : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  rw [projectedEvAdjoint_pairing, X.dimension_eq cylinders h _ x.eq]

theorem projectedState_pairing_eq
    (a b : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod X Y)
    (c d : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod X' Y')
    (h : a ≫ imageDagger partitionFunction traceFolds b = c ≫ imageDagger partitionFunction traceFolds d) :
    projectedState.{w} symmetricLaws a ≫ dagger (projectedState symmetricLaws b) =
      projectedState symmetricLaws c ≫ dagger (projectedState symmetricLaws d) := by
  apply (cancel_mono (imageUnit spatial partitionFunction traceFolds).hom).mp
  rw [Category.assoc, Category.assoc, projectedState_dagger_map, projectedState_dagger_map,
    ← Category.assoc, ← Category.assoc, projectedState_map, projectedState_map,
    Category.assoc, Category.assoc, ← imageMap_comp, ← imageMap_comp, h]

theorem projectedCoev_balance_tensor
    (f : ofProjector.{w} X ⟶ ofProjector X)
    (g : ofProjector.{w} (symmetricLaws.dualObj x) ⟶ ofProjector (symmetricLaws.dualObj x)) :
    projectedCoev symmetricLaws x ≫ (f ⊠ₘ g) ≫ dagger (projectedCoev symmetricLaws x) =
      projectedEvAdjoint symmetricLaws twistLaws x ≫ (g ⊠ₘ f) ≫ dagger (projectedEvAdjoint symmetricLaws
        twistLaws x) := by
  have he := projectedState_pairing_eq.{w} symmetricLaws _ _ _ _
    (symmetricLaws.coev_balance_tensor twistLaws x (imageCompress f) (imageCompress g))
  rw [projectedState_tensorMap, projectedState_tensorMap, imageMap_compress,
    imageMap_compress, Category.assoc, Category.assoc] at he
  exact he

theorem projectedCoev_balance (f : ofProjector.{w} X ⟶ ofProjector X) :
    projectedCoev symmetricLaws x ≫ (f ⊠ₘ 𝟙 (ofProjector (symmetricLaws.dualObj x))) ≫
      dagger (projectedCoev symmetricLaws x) =
      projectedEvAdjoint symmetricLaws twistLaws x ≫ (𝟙 (ofProjector (symmetricLaws.dualObj x)) ⊠ₘ f) ≫
        dagger (projectedEvAdjoint symmetricLaws twistLaws x) :=
  projectedCoev_balance_tensor symmetricLaws twistLaws x f (𝟙 _)

theorem projectedEvAdjoint_balance
    (g : ofProjector.{w} (symmetricLaws.dualObj x) ⟶ ofProjector (symmetricLaws.dualObj x)) :
    projectedEvAdjoint symmetricLaws twistLaws x ≫ (g ⊠ₘ 𝟙 (ofProjector X)) ≫
      dagger (projectedEvAdjoint symmetricLaws twistLaws x) =
      projectedCoev symmetricLaws x ≫ (𝟙 (ofProjector X) ⊠ₘ g) ≫ dagger (projectedCoev symmetricLaws x) :=
  (projectedCoev_balance_tensor symmetricLaws twistLaws x (𝟙 _) g).symm

theorem projectedCoev_trace {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (resolution : sectors.Resolution X)
    (f : ofProjector.{w} X ⟶ ofProjector X) :
    projectedCoev symmetricLaws x ≫ (f ⊠ₘ 𝟙 (ofProjector (symmetricLaws.dualObj x))) ≫
      dagger (projectedCoev symmetricLaws x) =
      (resolution.decomposition.operator cylinders resolution.decomposition (imageCompress f)).trace • 𝟙
        (tensorUnit spatial partitionFunction traceFolds) := by
  have he := projectedState_pairing.{w} symmetricLaws _ _ (symmetricLaws.coev_trace x resolution
    (imageCompress f))
  rw [projectedState_tensorMap, imageMap_compress, imageMap_id, Category.assoc] at he
  exact he

theorem projectedEvAdjoint_trace {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (resolution : sectors.Resolution X)
    (f : ofProjector.{w} X ⟶ ofProjector X) :
    projectedEvAdjoint symmetricLaws twistLaws x ≫ (𝟙 (ofProjector (symmetricLaws.dualObj x)) ⊠ₘ f) ≫
        dagger (projectedEvAdjoint symmetricLaws twistLaws x) =
      (resolution.decomposition.operator cylinders resolution.decomposition (imageCompress f)).trace • 𝟙
        (tensorUnit spatial partitionFunction traceFolds) := by
  rw [← projectedCoev_balance, projectedCoev_trace symmetricLaws x resolution]

end CBU
end Wormholes.TracePairingData
