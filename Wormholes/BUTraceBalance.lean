module

public import Wormholes.BUProjectorImageDuality
public import Wormholes.BUImageBalance

/-!
# Equality of the two traces of an endomorphism of a projector image

Identifying the conjugate of X with the image of the transposed
projector preserves the contractions with coev_X and ev_X†.
They give the same trace for every endomorphism of X.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (twistLaws :
    boundaryOps.TwistLaws)
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {I X Y Y' : CBU.{w} bordisms partitionFunction traceFolds} {A : ProjectorImage bordisms partitionFunction
    traceFolds} (a : A.HSProjector)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem close_change_right (h : Y = Y') (p : I ⟶ X ⊠ Y) (p' : I ⟶ X ⊠ Y')
    (hp : p ≫ (𝟙 X ⊠ₘ (eqToIso h).hom) = p') (f : X ⟶ X) :
    p ≫ (f ⊠ₘ 𝟙 Y) ≫ dagger p = p' ≫ (f ⊠ₘ 𝟙 Y') ≫ dagger p' := by
  subst Y'
  change p ≫ (𝟙 X ⊠ₘ 𝟙 Y) = p' at hp
  rw [tensorMap_id, Category.comp_id] at hp
  rw [hp]

private theorem close_change_left (h : Y = Y') (p : I ⟶ Y ⊠ X) (p' : I ⟶ Y' ⊠ X)
    (hp : p ≫ ((eqToIso h).hom ⊠ₘ 𝟙 X) = p') (f : X ⟶ X) :
    p ≫ (𝟙 Y ⊠ₘ f) ≫ dagger p = p' ≫ (𝟙 Y' ⊠ₘ f) ≫ dagger p' := by
  subst Y'
  change p ≫ (𝟙 Y ⊠ₘ 𝟙 X) = p' at hp
  rw [tensorMap_id, Category.comp_id] at hp
  rw [hp]

theorem barCoev_balance (f : ofProjector.{w} A ⟶ ofProjector A) :
    barCoev symmetricLaws unitorLaws a ≫ (f ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws (ofProjector A))) ≫
      dagger (barCoev symmetricLaws unitorLaws a) =
      barEvAdjoint symmetricLaws unitorLaws twistLaws a ≫ (𝟙 (barObject symmetricLaws unitorLaws
        (ofProjector A)) ⊠ₘ f) ≫
        dagger (barEvAdjoint symmetricLaws unitorLaws twistLaws a) := by
  rw [close_change_right symmetricLaws _ _ _ (barCoev_map symmetricLaws unitorLaws a) f,
    close_change_left symmetricLaws _ _ _ (barEvAdjoint_map symmetricLaws unitorLaws twistLaws a) f,
    projectedCoev_balance]

theorem barCoev_pairing :
    barCoev.{w} symmetricLaws unitorLaws a ≫ dagger (barCoev symmetricLaws unitorLaws a) =
      ((‖a.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  have h := close_change_right symmetricLaws _ _ _ (barCoev_map.{w} symmetricLaws unitorLaws a) (𝟙 _)
  simpa only [tensorMap_id, Category.id_comp, projectedCoev_pairing] using h

theorem barEvAdjoint_pairing :
    barEvAdjoint.{w} symmetricLaws unitorLaws twistLaws a ≫ dagger (barEvAdjoint symmetricLaws unitorLaws
      twistLaws a) =
      ((‖a.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  have h := close_change_left symmetricLaws _ _ _ (barEvAdjoint_map.{w} symmetricLaws unitorLaws twistLaws a)
    (𝟙 _)
  simpa only [tensorMap_id, Category.id_comp, projectedEvAdjoint_pairing] using h

end Wormholes.TracePairingData.CBU
