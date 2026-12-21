module

public import Wormholes.BUAmbientMap
public import Wormholes.BUTensorCornerIso
public import Wormholes.BUBarFunctor
public import Wormholes.BUBarTensorSums

/-!
# Conjugation and tensor products on projection images

Use naturality on the two support projections to restrict each
comparison to a unitary. The order-preserving and order-reversing
comparisons use their respective geometric identities on labels.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4500

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {X X' Y Y' : CBU.{w} bordisms partitionFunction traceFolds}

/-- Conjugating the operator and the two supports commutes with restriction. -/
theorem AmbientMap.bar {f : X ⟶ Y} {v : X.ambient ⟶ Y.ambient} (hf : AmbientMap f v)
    (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) :
    AmbientMap (barMap symmetricLaws unitorLaws f) (barSumMap symmetricLaws unitorLaws v) where
  src := by
    change barSumMap symmetricLaws unitorLaws f.val = barSumMap symmetricLaws unitorLaws X.projector ≫
      barSumMap symmetricLaws unitorLaws v
    rw [hf.src, barSumMap_comp]
  tgt := by
    change barSumMap symmetricLaws unitorLaws f.val = barSumMap symmetricLaws unitorLaws v ≫
      barSumMap symmetricLaws unitorLaws Y.projector
    rw [hf.tgt, barSumMap_comp]

variable (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

section Ordered

variable (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B))
  (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

/-- Restrict the order-preserving geometric comparison. -/
def barTensorIso (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    barObject symmetricLaws unitorLaws X ⊠ barObject symmetricLaws unitorLaws Y ≅ barObject symmetricLaws
      unitorLaws (X ⊠ Y) :=
  restrictUnitary (X := barObject symmetricLaws unitorLaws X ⊠ barObject symmetricLaws unitorLaws Y)
    (Y := barObject symmetricLaws unitorLaws (X ⊠ Y))
    (barSumTensor symmetricLaws μ X.ambient Y.ambient) (barSumTensor_dagger symmetricLaws μ X.ambient Y.ambient)
    (dagger_barSumTensor symmetricLaws μ X.ambient Y.ambient) (barSumTensor_natural symmetricLaws unitorLaws
      μ hμ X.projector Y.projector)

theorem barTensorIso_unitary (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (barTensorIso symmetricLaws unitorLaws μ hμ X Y).inv = dagger (barTensorIso symmetricLaws unitorLaws μ
      hμ X Y).hom := rfl

theorem ambient_barTensorIso (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (barTensorIso symmetricLaws unitorLaws μ hμ X Y).hom (barSumTensor symmetricLaws μ X.ambient
      Y.ambient) :=
  ⟨rfl, barSumTensor_natural symmetricLaws unitorLaws μ hμ X.projector Y.projector⟩

theorem barTensorIso_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (barMap symmetricLaws unitorLaws f ⊠ₘ barMap symmetricLaws unitorLaws g) ≫
      (barTensorIso symmetricLaws unitorLaws μ hμ X' Y').hom =
      (barTensorIso symmetricLaws unitorLaws μ hμ X Y).hom ≫ barMap symmetricLaws unitorLaws (f ⊠ₘ g) := by
  have hf := AmbientMap.self f
  have hg := AmbientMap.self g
  have l := (hf.bar symmetricLaws unitorLaws).tensor (hg.bar symmetricLaws unitorLaws)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (hf.tensor hg symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue).bar symmetricLaws unitorLaws
  exact (l.comp (ambient_barTensorIso symmetricLaws unitorLaws μ hμ X' Y')).eq
    ((ambient_barTensorIso symmetricLaws unitorLaws μ hμ X Y).comp r) (barSumTensor_natural symmetricLaws
      unitorLaws μ hμ f.val g.val)

end Ordered

section Reversed

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A)) (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

/-- Restrict the comparison with the two conjugate factors reversed. -/
def barTensorRevIso (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    barObject symmetricLaws unitorLaws Y ⊠ barObject symmetricLaws unitorLaws X ≅ barObject symmetricLaws
      unitorLaws (X ⊠ Y) :=
  restrictUnitary (X := barObject symmetricLaws unitorLaws Y ⊠ barObject symmetricLaws unitorLaws X)
    (Y := barObject symmetricLaws unitorLaws (X ⊠ Y))
    (barSumTensorRev symmetricLaws ν X.ambient Y.ambient) (barSumTensorRev_dagger symmetricLaws ν X.ambient
      Y.ambient)
    (dagger_barSumTensorRev symmetricLaws ν X.ambient Y.ambient) (barSumTensorRev_natural symmetricLaws
      unitorLaws boundaryGeometry ν hν X.projector Y.projector)

theorem barTensorRevIso_unitary (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y).inv =
      dagger (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y).hom := rfl

theorem ambient_barTensorRevIso (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y).hom (barSumTensorRev
      symmetricLaws ν X.ambient Y.ambient) :=
  ⟨rfl, barSumTensorRev_natural symmetricLaws unitorLaws boundaryGeometry ν hν X.projector Y.projector⟩

theorem barTensorRevIso_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (barMap symmetricLaws unitorLaws g ⊠ₘ barMap symmetricLaws unitorLaws f) ≫
      (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X' Y').hom =
      (barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y).hom ≫
        barMap symmetricLaws unitorLaws (f ⊠ₘ g) := by
  have hf := AmbientMap.self f
  have hg := AmbientMap.self g
  have l := (hg.bar symmetricLaws unitorLaws).tensor (hf.bar symmetricLaws unitorLaws)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (hf.tensor hg symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue).bar symmetricLaws unitorLaws
  exact (l.comp (ambient_barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X' Y')).eq
    ((ambient_barTensorRevIso symmetricLaws unitorLaws boundaryGeometry ν hν X Y).comp r)
    (barSumTensorRev_natural symmetricLaws unitorLaws boundaryGeometry ν hν f.val g.val)

end Reversed

end Wormholes.TracePairingData.CBU
