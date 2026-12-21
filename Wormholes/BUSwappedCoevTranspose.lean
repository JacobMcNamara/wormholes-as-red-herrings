module

public import Wormholes.BUFiniteConjugateEquations
public import Wormholes.BUDualizable
public import Wormholes.BUTensorCornerIso

/-!
# Sliding across the swapped coevaluation

The symmetry moves the first leg of the finite coevaluation to the second.
Applying the sliding formula there and again on the conjugate objects
compares the two double conjugation paths after preparation by this coevaluation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (boundaryGeometry :
    boundaryOps.BoundaryGeometry)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- The symmetry applied to the coevaluation of a finite object. -/
def swappedCoev (hx : IsFiniteDimensional cylinders X) :
    tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws X ⊠ X :=
  finiteCoev symmetricLaws unitorLaws hx ≫ (tensorSwap symmetricLaws X (barObject symmetricLaws unitorLaws
    X)).hom

theorem swappedCoev_slide (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (f : X ⟶ Y) :
    swappedCoev symmetricLaws unitorLaws hx ≫ (𝟙 _ ⊠ₘ f) =
      swappedCoev symmetricLaws unitorLaws hy ≫ (barMap symmetricLaws unitorLaws (dagger f) ⊠ₘ 𝟙 _) := by
  simp only [swappedCoev, Category.assoc, ← tensorSwap_natural]
  rw [← Category.assoc, finiteCoev_slide symmetricLaws unitorLaws hx hy, Category.assoc]

/-- Two maps identifying the swapped coevaluations with the conjugate coevaluations satisfy
the naturality equation after precomposition with the swapped coevaluation. -/
theorem swappedCoev_natural_double (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (p : X ⟶ barObject symmetricLaws boundaryGeometry.unitorLaws (barObject symmetricLaws
      boundaryGeometry.unitorLaws X))
    (q : Y ⟶ barObject symmetricLaws boundaryGeometry.unitorLaws (barObject symmetricLaws
      boundaryGeometry.unitorLaws Y))
    (hp : swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫ (𝟙 _ ⊠ₘ p) =
      finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hx.bar symmetricLaws boundaryGeometry))
    (hq : swappedCoev symmetricLaws boundaryGeometry.unitorLaws hy ≫ (𝟙 _ ⊠ₘ q) =
      finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hy.bar symmetricLaws boundaryGeometry))
    (f : X ⟶ Y) :
    swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫ (𝟙 _ ⊠ₘ (f ≫ q)) =
      swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫
        (𝟙 _ ⊠ₘ (p ≫ barMap symmetricLaws boundaryGeometry.unitorLaws (barMap symmetricLaws
          boundaryGeometry.unitorLaws f))) := by
  have hc := finiteCoev_slide symmetricLaws boundaryGeometry.unitorLaws (hy.bar symmetricLaws boundaryGeometry)
    (hx.bar symmetricLaws boundaryGeometry)
    (barMap symmetricLaws boundaryGeometry.unitorLaws (dagger f))
  rw [← barMap_dagger, dagger_dagger, ← hq, ← hp] at hc
  calc
    _ = (swappedCoev symmetricLaws boundaryGeometry.unitorLaws hx ≫ (𝟙 _ ⊠ₘ f)) ≫ (𝟙 _ ⊠ₘ q) := by
      rw [Category.assoc, ← tensorMap_comp, Category.id_comp]
    _ = _ := by
      rw [swappedCoev_slide symmetricLaws boundaryGeometry.unitorLaws hx hy]
      simpa only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id] using hc

end Wormholes.TracePairingData.CBU
