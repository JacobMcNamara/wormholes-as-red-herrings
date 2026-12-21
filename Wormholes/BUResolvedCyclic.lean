module

public import Wormholes.BUCoevAndEvAdjoint

/-!
# Cyclicity and adjoints for finite coevaluation closures

Sliding an arrow through a coevaluation and its adjoint through an evaluation gives
the same contraction for either order of composition. Both closures
are compared as endomorphisms of the tensor unit.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.SectorResolution

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (d : SectorResolution X) (e : SectorResolution Y)
  [Fintype d.occurrences] [Fintype e.occurrences]

local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem resolvedEv_slide (g : Y ⟶ X) :
    (g ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws X)) ≫ dagger (d.resolvedCoev symmetricLaws unitorLaws) =
      (𝟙 Y ⊠ₘ barMap symmetricLaws unitorLaws (dagger g)) ≫ dagger (e.resolvedCoev symmetricLaws
        unitorLaws) := by
  simpa only [dagger_comp, ← tensorMap_dagger, dagger_id, dagger_dagger, barMap_dagger] using
    congrArg dagger (d.resolvedCoev_slide symmetricLaws unitorLaws e (dagger g))

theorem resolvedCoev_cyclic (f : X ⟶ Y) (g : Y ⟶ X) :
    d.resolvedCoev symmetricLaws unitorLaws ≫ ((f ≫ g) ⊠ₘ 𝟙 _) ≫ dagger (d.resolvedCoev symmetricLaws
      unitorLaws) =
      e.resolvedCoev symmetricLaws unitorLaws ≫ ((g ≫ f) ⊠ₘ 𝟙 _) ≫ dagger (e.resolvedCoev symmetricLaws
        unitorLaws) := by
  have h := congrArg (fun a => d.resolvedCoev symmetricLaws unitorLaws ≫
    (f ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws X)) ≫ a)
    (d.resolvedEv_slide symmetricLaws unitorLaws e g)
  have h' := congrArg (fun a => (a ≫ (f ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws Y))) ≫
    dagger (e.resolvedCoev symmetricLaws unitorLaws))
    (e.resolvedCoev_slide symmetricLaws unitorLaws d g)
  simp only [← Category.assoc (f ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws X)), ← tensorMap_comp,
    Category.id_comp, Category.comp_id] at h
  simp only [Category.assoc _ _ (f ⊠ₘ 𝟙 (barObject symmetricLaws unitorLaws Y)), ← tensorMap_comp,
    Category.id_comp, Category.comp_id] at h'
  refine h.trans ?_
  simpa only [Category.assoc] using h'.symm

theorem resolvedCoev_dagger (f : X ⟶ X) :
    d.resolvedCoev symmetricLaws unitorLaws ≫ (dagger f ⊠ₘ 𝟙 _) ≫ dagger (d.resolvedCoev symmetricLaws
      unitorLaws) =
      dagger (d.resolvedCoev symmetricLaws unitorLaws ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (d.resolvedCoev symmetricLaws
        unitorLaws)) := by
  simp only [dagger_comp, dagger_dagger, ← tensorMap_dagger, dagger_id, Category.assoc]

end Wormholes.TracePairingData.CBU.SectorResolution
