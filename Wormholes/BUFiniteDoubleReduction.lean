module

public import Wormholes.BUFiniteConjugateEquations
public import Wormholes.BUDualizable
public import Wormholes.BUBarEquivalence
public import Wormholes.BUTensorWeakSum

/-!
# Reduction of the equation for j_† to simple objects

Restrict the first tensor factor in ev_X† to each conjugate summand.
Transposing the corresponding inclusion and projection reduces the
equation (1_{X̄} ⊔ j_†(X)) ∘ ev_X† = coev_{X̄} to that summand.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {X Y V W : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem bar_first_ext (unitorLaws : boundaryOps.UnitorLaws)
    (d : SectorResolution X) [Fintype d.occurrences]
    {f g : V ⟶ barObject symmetricLaws unitorLaws X ⊠ W}
    (h : ∀ i : d.occurrences, f ≫ (dagger (barMap symmetricLaws unitorLaws i.val.inclusion) ⊠ₘ 𝟙 W) =
      g ≫ (dagger (barMap symmetricLaws unitorLaws i.val.inclusion) ⊠ₘ 𝟙 W)) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← tensorMap_id,
    ← d.sum_bar_id symmetricLaws unitorLaws, tensorMap_sum_left, Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.id_comp (𝟙 W), tensorMap_comp, ← Category.assoc, ← Category.assoc, h i]

private theorem finiteCoev_double_restrict (hx : IsFiniteDimensional cylinders X)
    (hy : IsFiniteDimensional cylinders Y) (i : Y ⟶ X)
    (h : finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws hy ≫
      (𝟙 _ ⊠ₘ geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws Y) =
        finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hy.bar symmetricLaws boundaryGeometry)) :
    (finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws hx ≫
      (𝟙 _ ⊠ₘ geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws X)) ≫
        (dagger (barMap symmetricLaws boundaryGeometry.unitorLaws i) ⊠ₘ 𝟙 _) =
    finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hx.bar symmetricLaws boundaryGeometry) ≫
      (dagger (barMap symmetricLaws boundaryGeometry.unitorLaws i) ⊠ₘ 𝟙 _) := by
  have ho := finiteEvAdjoint_slide symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws hy hx i
  rw [barMap_dagger] at ho
  have hc := finiteCoev_slide symmetricLaws boundaryGeometry.unitorLaws (hx.bar symmetricLaws boundaryGeometry)
    (hy.bar symmetricLaws boundaryGeometry)
    (dagger (barMap symmetricLaws boundaryGeometry.unitorLaws i))
  rw [dagger_dagger] at hc
  calc
    _ = (finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws hx ≫
          (dagger (barMap symmetricLaws boundaryGeometry.unitorLaws i) ⊠ₘ 𝟙 _)) ≫
          (𝟙 _ ⊠ₘ geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws X) := by
      simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [← ho, hc, ← h]
      simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, geometricBarSquare_natural]

/-- The identification X ≅ X̄̄ from geometry carries ev_X† to coev_{X̄}
if it does so on the images of minimal projectors. -/
theorem finiteCoev_double_of_sectors (hx : IsFiniteDimensional cylinders X)
    (h : ∀ (A : ProjectorImage bordisms partitionFunction traceFolds) (a : A.IsMinimal),
      let hA := (sector_of_minimal.{w} cylinders A a).finiteDimensional cylinders
      finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws hA ≫
        (𝟙 _ ⊠ₘ geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (ofProjector A)) =
        finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hA.bar symmetricLaws boundaryGeometry)) :
    finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws hx ≫
      (𝟙 _ ⊠ₘ geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws X) =
      finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hx.bar symmetricLaws boundaryGeometry) := by
  obtain ⟨d⟩ := atomic cylinders X
  let _ := (finiteDimensional_iff cylinders d).mp hx
  let _ := Fintype.ofFinite d.occurrences
  refine bar_first_ext symmetricLaws boundaryGeometry.unitorLaws d fun i => ?_
  exact finiteCoev_double_restrict symmetricLaws boundaryGeometry hx ((d.sector cylinders i).finiteDimensional
    cylinders)
    i.val.inclusion (h i.val.obj i.val.minimal)

end Wormholes.TracePairingData.CBU
