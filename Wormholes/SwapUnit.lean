module

public import Wormholes.SwapInverse
public import Wormholes.FusionIsos

/-!
# Compatibility of the swap with the tensor unit

The boundary identity for the actual empty object descends to the two
restricted unitors. Naturality of the restricted swap then transports the
equation across the chosen isomorphism to the representative of the unit.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y X' Y' : ProjectorImage bordisms partitionFunction traceFolds}

/-- Naturality of the restricted swap for all arrows between projections
with Hilbert representatives. -/
theorem swapIso_natural (x : X.HSProjector) (y : Y.HSProjector) (x' : X'.HSProjector) (y' : Y'.HSProjector)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing f g ≫ (symmetricLaws.swapIso x' y').hom =
      (symmetricLaws.swapIso x y).hom ≫ symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom
        partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing g f := by
  let t := symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing f g
  let w := symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing g f
  have hf := ProjectorImage.regularL_apply_source f x.ket x.eq
  have hg := ProjectorImage.regularL_apply_source g y.ket y.eq
  apply Subtype.ext
  funext A
  ext v
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap X'.obj Y'.obj) A
      ((symmetricLaws.prod X' Y').projector A (t.val A v)) =
    w.val A (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap X.obj Y.obj) A
      ((symmetricLaws.prod X Y).projector A v))
  rw [t.property.2.1]
  have hs := KetBoundaryIsos.swap_compose partitionFunction traceFolds symmetricLaws.coherent (f.val X.obj
    x.ket) (g.val Y.obj y.ket)
    ((symmetricLaws.prod X Y).projector A v)
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap X'.obj Y'.obj) A
      (regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _ (f.val X.obj
        x.ket) (g.val Y.obj y.ket)) A
        ((symmetricLaws.prod X Y).projector A v)) =
    regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _ (g.val Y.obj y.ket)
      (f.val X.obj x.ket)) A
      (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap X.obj Y.obj) A
        ((symmetricLaws.prod X Y).projector A v)) at hs
  rw [← symmetricLaws.ketBoundaryIsos.partialComposition.product_regular partitionFunction traceFolds
    symmetricLaws.coherent.gluing,
    ← symmetricLaws.ketBoundaryIsos.partialComposition.product_regular partitionFunction traceFolds
      symmetricLaws.coherent.gluing, hf, hg] at hs
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap X'.obj Y'.obj) A
      (t.val A ((symmetricLaws.prod X Y).projector A v)) =
    w.val A (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap X.obj Y.obj) A
      ((symmetricLaws.prod X Y).projector A v)) at hs
  rw [t.property.2.2] at hs
  exact hs

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (unitorLaws :
  boundaryOps.UnitorLaws)
  (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A)

include h

/-- Swapping the actual empty boundary past a projection takes its
left unitor to its right unitor. -/
theorem unitLIso_swap (x : X.HSProjector) :
    (symmetricLaws.unitLIso x unitorLaws).hom ≫ (symmetricLaws.swapIso (ProjectorImage.emptyHSProjector
      partitionFunction traceFolds spatial) x).hom =
      (symmetricLaws.unitRIso x unitorLaws).hom := by
  have he := symmetricLaws.ketBoundaryIsos.postFamily_comp partitionFunction symmetricLaws.posts
    (boundaryOps.swap spatial.empty X.obj) (boundaryOps.unitL X.obj)
  rw [h] at he
  apply Subtype.ext
  funext A
  ext v
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.swap spatial.empty X.obj) A
      ((symmetricLaws.prod (identityProjector partitionFunction traceFolds spatial.empty) X).projector A
        ((symmetricLaws.unitLIso x unitorLaws).hom.val A v)) =
    symmetricLaws.ketBoundaryIsos.postFamily partitionFunction (boundaryOps.unitR X.obj) A (X.projector A v)
  rw [(symmetricLaws.unitLIso x unitorLaws).hom.property.2.1]
  exact DFunLike.congr_fun (congrFun he.symm A) (X.projector A v)

/-- The same equation holds with the chosen simple representative of
the unit, using the same identifying isomorphism in both unitors. -/
theorem unitLSector_swap (i : sectors.Index) :
    (symmetricLaws.unitLSector sectors unitorLaws i).hom ≫ (symmetricLaws.swapSector sectors
      (sectors.unitIndex spatial) i).hom =
      (symmetricLaws.unitRSector sectors unitorLaws i).hom := by
  let x := (sectors.rep i).hsProjector cylinders (sectors.minimal i)
  let y := (sectors.rep (sectors.unitIndex spatial)).hsProjector cylinders (sectors.minimal
    (sectors.unitIndex spatial))
  let v := (sectors.unitIso spatial).symm.hom
  change ((symmetricLaws.unitLIso x unitorLaws).hom ≫
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing v (𝟙 _)) ≫
      (symmetricLaws.swapIso y x).hom =
    (symmetricLaws.unitRIso x unitorLaws).hom ≫ symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom
      partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing (𝟙 _) v
  rw [Category.assoc, symmetricLaws.swapIso_natural (ProjectorImage.emptyHSProjector partitionFunction
    traceFolds spatial) x y x v (𝟙 _),
    ← Category.assoc, symmetricLaws.unitLIso_swap unitorLaws h x]

/-- Matrix form of the compatibility between the two unitors. -/
theorem unitLMatrix_swap (i : sectors.Index) :
    symmetricLaws.swapMatrix sectors (sectors.unitIndex spatial) i * symmetricLaws.unitLMatrix sectors
      unitorLaws i = symmetricLaws.unitRMatrix sectors unitorLaws i := by
  have he := (simpleDecomposition sectors i).matrix_comp cylinders (symmetricLaws.fusionDecomposition sectors
    (sectors.unitIndex spatial) i)
    (symmetricLaws.fusionDecomposition sectors i (sectors.unitIndex spatial))
      (symmetricLaws.unitLSector sectors unitorLaws i).hom
    (symmetricLaws.swapSector sectors (sectors.unitIndex spatial) i).hom
  rw [symmetricLaws.unitLSector_swap sectors unitorLaws h i] at he
  exact he.symm

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
