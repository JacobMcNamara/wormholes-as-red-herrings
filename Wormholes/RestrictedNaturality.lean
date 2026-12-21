module

public import Wormholes.SwapUnit

/-!
# Naturality of structural isomorphisms on projection objects

An arrow out of a projection with a Hilbert representative is itself
represented by a Hilbert arrow. Thus the completed naturality equations
for the associator and the unitors descend to the supported arrows.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V X' Y' V' : ProjectorImage bordisms partitionFunction traceFolds}

/-- Tensor products of Hilbert representatives represent tensor products
of supported arrows, including arrows with different endpoints. -/
theorem regularL_tensorHom {f : X ⟶ X'} {g : Y ⟶ Y'}
    {a : bordisms.HSHom partitionFunction X.obj X'.obj} {b : bordisms.HSHom partitionFunction Y.obj Y'.obj}
    (ha : regularL partitionFunction traceFolds a = f.val) (hb : regularL partitionFunction traceFolds b =
      g.val) :
    regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _ a b) =
      (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing f g).val := by
  rw [← symmetricLaws.ketBoundaryIsos.partialComposition.product_regular partitionFunction traceFolds
    symmetricLaws.coherent.gluing, ha, hb]
  rfl

/-- A commuting square on completed arrows restricts to a square on
projection objects. The intermediate projection is removed by support. -/
theorem restricted_naturality {f : X ⟶ X'} {g : Y ⟶ Y'} {s : X ⟶ Y} {t : X' ⟶ Y'}
    (u : boundaryOps.Iso X.obj Y.obj) (v : boundaryOps.Iso X'.obj Y'.obj)
    (hs : s.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u A).comp (X.projector A))
    (ht : t.val = fun A => (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction v A).comp
      (X'.projector A))
    {a : bordisms.HSHom partitionFunction X.obj X'.obj} {b : bordisms.HSHom partitionFunction Y.obj Y'.obj}
    (ha : regularL partitionFunction traceFolds a = f.val) (hb : regularL partitionFunction traceFolds b = g.val)
    (hn : ∀ (A : Obj) (w : bordisms.HSHom partitionFunction A X.obj),
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A v (compose partitionFunction traceFolds
        _ _ _ a w) =
        compose partitionFunction traceFolds _ _ _ b (symmetricLaws.ketBoundaryIsos.postUnitary
          partitionFunction A u w)) :
    f ≫ t = s ≫ g := by
  apply Subtype.ext
  funext A
  ext w
  change t.val A (f.val A w) = g.val A (s.val A w)
  rw [ht, hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, f.property.2.1]
  have h := hn A (X.projector A w)
  change symmetricLaws.ketBoundaryIsos.postFamily partitionFunction v A (regularL partitionFunction traceFolds
    a A (X.projector A w)) =
    regularL partitionFunction traceFolds b A (symmetricLaws.ketBoundaryIsos.postFamily partitionFunction u A
      (X.projector A w)) at h
  rw [ha, hb, f.property.2.2] at h
  exact h

/-- Naturality of reassociation for supported arrows in all three variables. -/
theorem assocIso_natural (x : X.HSProjector) (y : Y.HSProjector) (z : V.HSProjector)
    (x' : X'.HSProjector) (y' : Y'.HSProjector) (z' : V'.HSProjector)
    (f : X ⟶ X') (g : Y ⟶ Y') (k : V ⟶ V') :
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
        (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing f g) k ≫
      (symmetricLaws.assocIso x' y' z').hom =
    (symmetricLaws.assocIso x y z).hom ≫ symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom
      partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing
      f (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing g k) := by
  have hf := ProjectorImage.regularL_apply_source f x.ket x.eq
  have hg := ProjectorImage.regularL_apply_source g y.ket y.eq
  have hk := ProjectorImage.regularL_apply_source k z.ket z.eq
  refine symmetricLaws.restricted_naturality (boundaryOps.assoc X.obj Y.obj V.obj)
    (boundaryOps.assoc X'.obj Y'.obj V'.obj)
    rfl rfl (symmetricLaws.regularL_tensorHom (symmetricLaws.regularL_tensorHom hf hg) hk)
      (symmetricLaws.regularL_tensorHom hf (symmetricLaws.regularL_tensorHom hg hk)) ?_
  intro A w
  exact KetBoundaryIsos.assoc_compose partitionFunction traceFolds symmetricLaws.coherent _ _ _ w

/-- Naturality of the left unitor for a supported arrow. -/
theorem unitLIso_natural (unitorLaws : boundaryOps.UnitorLaws) (x : X.HSProjector) (x' : X'.HSProjector)
    (f : X ⟶ X') :
    f ≫ (symmetricLaws.unitLIso x' unitorLaws).hom = (symmetricLaws.unitLIso x unitorLaws).hom ≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (𝟙 (identityProjector partitionFunction traceFolds spatial.empty)) f := by
  have hf := ProjectorImage.regularL_apply_source f x.ket x.eq
  refine symmetricLaws.restricted_naturality (boundaryOps.unitL X.obj) (boundaryOps.unitL X'.obj) rfl rfl hf
    (symmetricLaws.regularL_tensorHom (f := 𝟙 (identityProjector partitionFunction traceFolds spatial.empty))
      (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial).eq hf) ?_
  intro A w
  exact symmetricLaws.ketBoundaryIsos.unitL_compose partitionFunction traceFolds unitorLaws _ w

/-- Naturality of the right unitor for a supported arrow. -/
theorem unitRIso_natural (unitorLaws : boundaryOps.UnitorLaws) (x : X.HSProjector) (x' : X'.HSProjector)
    (f : X ⟶ X') :
    f ≫ (symmetricLaws.unitRIso x' unitorLaws).hom = (symmetricLaws.unitRIso x unitorLaws).hom ≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing f (𝟙 (identityProjector partitionFunction traceFolds spatial.empty)) := by
  have hf := ProjectorImage.regularL_apply_source f x.ket x.eq
  refine symmetricLaws.restricted_naturality (boundaryOps.unitR X.obj) (boundaryOps.unitR X'.obj) rfl rfl hf
    (symmetricLaws.regularL_tensorHom (g := 𝟙 (identityProjector partitionFunction traceFolds spatial.empty)) hf
      (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial).eq) ?_
  intro A w
  exact symmetricLaws.ketBoundaryIsos.unitR_compose partitionFunction traceFolds unitorLaws _ w

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
