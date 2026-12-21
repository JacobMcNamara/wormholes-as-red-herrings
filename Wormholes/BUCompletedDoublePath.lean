module

public import Wormholes.BUBarSquareTensorCorner
public import Wormholes.BUDualizable
public import Wormholes.BUTensorSectorTest

/-!
# Tensor compatibility of the geometric double on the completion

Both paths are natural in each tensor factor. It suffices to compare
them after precomposition with pairs of finite sector inclusions,
which determine arrows even for infinite resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 44000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (boundaryGeometry :
    boundaryOps.BoundaryGeometry)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor tensorMap barMap barObject

/-- Naturality of the composite that doubles the factors separately. -/
theorem tensorDoublePath_natural {X X' Y Y' : CBU.{w} bordisms partitionFunction traceFolds} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (f ⊠ₘ g) ≫ tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X' Y' =
      tensorDoublePath symmetricLaws unitorLaws partitionFunction traceFolds μ hμ X Y ≫
        barMap symmetricLaws unitorLaws (barMap symmetricLaws unitorLaws (f ⊠ₘ g)) := by
  have hs := barTensorIso_natural symmetricLaws unitorLaws μ hμ (barMap symmetricLaws unitorLaws f)
    (barMap symmetricLaws unitorLaws g)
  have ht := congrArg (fun z => barMap symmetricLaws unitorLaws z) (barTensorIso_natural symmetricLaws
    unitorLaws μ hμ f g)
  rw [barMap_comp, barMap_comp] at ht
  unfold tensorDoublePath
  rw [← Category.assoc, ← tensorMap_comp, geometricBarSquare_natural,
    geometricBarSquare_natural, tensorMap_comp, Category.assoc,
    ← Category.assoc (barMap symmetricLaws unitorLaws (barMap symmetricLaws unitorLaws f) ⊠ₘ barMap
      symmetricLaws unitorLaws (barMap symmetricLaws unitorLaws g)),
    hs, Category.assoc, ht]
  simp only [Category.assoc]

private theorem tensor_ext_finite {X Y W : CBU.{w} bordisms partitionFunction traceFolds} {f g : X ⊠ Y ⟶ W}
    (h : ∀ {A B : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders A →
      IsFiniteDimensional cylinders B →
      ∀ (a : A ⟶ X) (b : B ⟶ Y), (a ⊠ₘ b) ≫ f = (a ⊠ₘ b) ≫ g) : f = g := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  apply d.tensor_ext_all symmetricLaws e
  intro i j
  have he := h ((d.sector cylinders i).finiteDimensional cylinders) ((e.sector cylinders j).finiteDimensional
    cylinders)
  rw [he]

/-- Compatibility on finite pairs implies compatibility on all projection images. -/
theorem tensorDoublePath_of_finite
    (h : ∀ {X Y : CBU.{w} bordisms partitionFunction traceFolds}, IsFiniteDimensional cylinders X →
      IsFiniteDimensional cylinders Y →
      tensorDoublePath symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds μ hμ X Y =
        geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (X ⊠ Y))
    (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    tensorDoublePath symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds μ hμ X Y =
      geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (X ⊠ Y) := by
  apply tensor_ext_finite symmetricLaws
  intro A B ha hb a b
  rw [tensorDoublePath_natural, h ha hb, geometricBarSquare_natural]

end Wormholes.TracePairingData.CBU
