module

public import Wormholes.BUTensorEmbedding
public import Wormholes.BUAmbientMap

/-!
# Tensor products of maps from summands

Tensoring the maps from two summands to the images of their
respective projections gives, up to the tensor comparison, the map
from the corresponding summand to the image of the tensor product
of the projections.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

namespace BUSum

private theorem entry_includeSummand_comp {X V : BUSum.{w} bordisms partitionFunction traceFolds} (f : X ⟶ V)
    (i : X.Index) (k : V.Index) :
    entry (X.includeSummand i ≫ f) PUnit.unit k = entry f i k := by
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  let : DecidableEq (singleton.{w} (X.summandObject i)).Index := fun a b => Classical.propDecidable (a = b)
  rw [entry_apply, comp_apply, includeSummand_apply, lp.single_apply_self, entry_apply]

private theorem collapse_single (X Y : CBUvN bordisms partitionFunction traceFolds) (A : Obj)
    (x : bordisms.HSHom partitionFunction A (disjointUnion.obj X.obj Y.obj)) :
    let _dec : DecidableEq (tensor disjointUnion (singleton.{w} X) (singleton.{w} Y)).Index :=
      fun a b => Classical.propDecidable (a = b)
    (tensorSingleton.{w} symmetricLaws X Y).val A (lp.single 2 (PUnit.unit, PUnit.unit) x)
      PUnit.unit = x := by
  intro dec
  unfold tensorSingleton
  rw [reindex_apply, symmetricLaws.ketBoundaryIsos.postUnitary_id partitionFunction _ symmetricLaws.posts.ident]
  exact lp.single_apply_self (E := fun k => bordisms.HSHom partitionFunction A
    ((tensor disjointUnion (singleton.{w} X) (singleton.{w} Y)).summand k)) 2 (PUnit.unit, PUnit.unit) x

private theorem entry_tensorSingleton_includeSummand_comp {X Y V : BUSum.{w} bordisms partitionFunction
    traceFolds}
    (f : tensor disjointUnion X Y ⟶ V) (i : X.Index) (j : Y.Index) (k : V.Index) :
    entry (tensorSingleton symmetricLaws (X.summandObject i) (Y.summandObject j) ≫
      (tensor disjointUnion X Y).includeSummand (i,j) ≫ f) (PUnit.unit, PUnit.unit) k = entry f (i,j) k := by
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  let : DecidableEq (tensor disjointUnion X Y).Index := fun a b => Classical.propDecidable (a = b)
  exact congrArg (fun y : bordisms.HSHom partitionFunction A ((tensor disjointUnion X Y).summand (i,j)) =>
    f.val A (lp.single (E := fun j => bordisms.HSHom partitionFunction A ((tensor disjointUnion X Y).summand
      j)) 2 (i,j) y) k)
    (collapse_single.{w} symmetricLaws (X.summandObject i) (Y.summandObject j) A x)

theorem tensorMap_includeSummand_comp {X Y V W : BUSum.{w} bordisms partitionFunction traceFolds}
    (f : X ⟶ V) (g : Y ⟶ W) (i : X.Index) (j : Y.Index) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (X.includeSummand i ≫ f) (Y.includeSummand j ≫ g) =
    tensorSingleton symmetricLaws (X.summandObject i) (Y.summandObject j) ≫
      (tensor disjointUnion X Y).includeSummand (i,j) ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing f
        g := by
  symm
  refine tensorMap_unique symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.coherent.gluing _ _ _ ?_
  rintro ⟨⟩ ⟨⟩ k l
  rw [entry_tensorSingleton_includeSummand_comp symmetricLaws, entry_includeSummand_comp,
    entry_includeSummand_comp]
  exact tensorMap_entry symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.coherent.gluing f g i j k l

end BUSum

namespace CBU

private theorem ambient_value {X Y : CBU.{w} bordisms partitionFunction traceFolds} {f : X ⟶ Y}
    {a : X.ambient ⟶ Y.ambient}
    (h : f.val = a) : AmbientMap f a := by
  subst a
  exact ⟨(source_support f).symm, (target_support f).symm⟩

theorem ambient_summandToImage (X : CBU.{w} bordisms partitionFunction traceFolds) (i : X.ambient.Index) :
    AmbientMap (X.summandToImage i) (X.ambient.includeSummand i ≫ X.projector) :=
  ambient_value rfl

theorem ambient_embeddingTensor (X Y : CBUvN bordisms partitionFunction traceFolds) :
    AmbientMap (embeddingTensor.{w} symmetricLaws X Y).hom (BUSum.tensorSingleton symmetricLaws X Y) :=
  ambient_value (embeddingTensor_hom_val symmetricLaws X Y)

attribute [local irreducible] CBU.instCategory BUSum.instCategory

theorem tensorMap_summandToImage (X Y : CBU.{w} bordisms partitionFunction traceFolds) (i : X.ambient.Index)
    (j : Y.ambient.Index) :
    tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
      (X.summandToImage i) (Y.summandToImage j) =
    (embeddingTensor symmetricLaws (X.ambient.summandObject i) (Y.ambient.summandObject j)).hom ≫
      (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing X
        Y).summandToImage (i,j) := by
  have l := (ambient_summandToImage X i).tensor (ambient_summandToImage Y j)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
  have a := ambient_embeddingTensor.{w} symmetricLaws (X.ambient.summandObject i) (Y.ambient.summandObject j)
  have b := ambient_summandToImage (tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.coherent.gluing X Y) (i,j)
  exact l.eq (a.comp b) (BUSum.tensorMap_includeSummand_comp symmetricLaws X.projector Y.projector i j)

end CBU

end Wormholes.TracePairingData
