module

public import Wormholes.FiberPost
public import Wormholes.RestrictedNaturality

/-!
# Structural postcomposition on tensor generators

Only the incoming simple representatives need Hilbert witnesses. The
target projection objects may be arbitrary.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} {i j k m : sectors.Index}

private theorem post_basisTensor_of_outKet (u : boundaryOps.Iso X.obj Y.obj) (z : FiberIndex cylinders sectors m)
    (f : sectors.rep m ⟶ X) (g : sectors.rep m ⟶ Y)
    (h : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj u ((repHSProjector
      cylinders sectors m).outKet f) =
      (repHSProjector cylinders sectors m).outKet g) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue u (sectors.basisTensor
      cylinders z f) = sectors.basisTensor cylinders z g := by
  have he : sectors.hsSectorMap cylinders m _ (symmetricLaws.ketBoundaryIsos.postFamily_mem partitionFunction
    symmetricLaws.glue traceFolds u)
      (sectors.sectorKet cylinders f) = sectors.sectorKet cylinders g := Subtype.ext h
  rw [sectors.fiberPost_apply, SectorRepresentatives.basisTensor, SectorRepresentatives.basisTensor,
    sectors.fiberMap_single, map_smul, he]

/-- Geometric reassociation acts on tensor generators through the
associator of their source representatives, for arbitrary target objects. -/
theorem post_assoc_basisTensor (z : FiberIndex cylinders sectors m)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (h : sectors.rep k ⟶ V)
    (s : sectors.rep m ⟶ symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.assoc X.obj
      Y.obj V.obj)
        (sectors.basisTensor cylinders z (s ≫ symmetricLaws.tensorMap (symmetricLaws.tensorMap f g) h)) =
      sectors.basisTensor cylinders z (s ≫ (symmetricLaws.assocSector sectors i j k).hom ≫
        symmetricLaws.tensorMap f (symmetricLaws.tensorMap g h)) := by
  refine post_basisTensor_of_outKet symmetricLaws sectors
    (X := symmetricLaws.prod (symmetricLaws.prod X Y) V) (Y := symmetricLaws.prod X (symmetricLaws.prod Y V))
    (boundaryOps.assoc X.obj Y.obj V.obj) z (s ≫ symmetricLaws.tensorMap (symmetricLaws.tensorMap f g) h)
    (s ≫ (symmetricLaws.assocSector sectors i j k).hom ≫ symmetricLaws.tensorMap f (symmetricLaws.tensorMap
      g h)) ?_
  let w : bordisms.HSHom partitionFunction (sectors.rep m).obj
      (disjointUnion.obj (disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj) (sectors.rep k).obj) :=
    (repHSProjector cylinders sectors m).outKet s
  have hw : (symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector
    (sectors.rep m).obj w = w :=
    s.property.2.1 _ _
  have hf := (repHSProjector cylinders sectors i).outKet_regular f
  have hg := (repHSProjector cylinders sectors j).outKet_regular g
  have hh := (repHSProjector cylinders sectors k).outKet_regular h
  have hn := KetBoundaryIsos.assoc_compose partitionFunction traceFolds symmetricLaws.coherent
    ((repHSProjector cylinders sectors i).outKet f) ((repHSProjector cylinders sectors j).outKet g)
    ((repHSProjector cylinders sectors k).outKet h) w
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj (boundaryOps.assoc
    X.obj Y.obj V.obj)
      (regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _
        (disjointUnion.tensor partitionFunction _ _ _ _ ((repHSProjector cylinders sectors i).outKet f)
          ((repHSProjector cylinders sectors j).outKet g))
        ((repHSProjector cylinders sectors k).outKet h)) (sectors.rep m).obj w) =
    regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _ ((repHSProjector
      cylinders sectors i).outKet f)
      (disjointUnion.tensor partitionFunction _ _ _ _ ((repHSProjector cylinders sectors j).outKet g)
        ((repHSProjector cylinders sectors k).outKet h)))
      (sectors.rep m).obj (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj
        (boundaryOps.assoc (sectors.rep i).obj (sectors.rep j).obj (sectors.rep k).obj) w) at hn
  have hfg := symmetricLaws.regularL_tensorHom (f := f) (g := g) hf hg
  have hgh := symmetricLaws.regularL_tensorHom (f := g) (g := h) hg hh
  erw [symmetricLaws.regularL_tensorHom (f := symmetricLaws.tensorMap f g) (g := h) hfg hh,
    symmetricLaws.regularL_tensorHom (f := f) (g := symmetricLaws.tensorMap g h) hf hgh] at hn
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj (boundaryOps.assoc
    X.obj Y.obj V.obj)
      ((symmetricLaws.tensorMap (symmetricLaws.tensorMap f g) h).val (sectors.rep m).obj w) =
    (symmetricLaws.tensorMap f (symmetricLaws.tensorMap g h)).val (sectors.rep m).obj
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj
        (boundaryOps.assoc (sectors.rep i).obj (sectors.rep j).obj (sectors.rep k).obj)
        ((symmetricLaws.prod (symmetricLaws.pairObj sectors i j) (sectors.rep k)).projector (sectors.rep
          m).obj w))
  rw [hw]
  exact hn

/-- Geometric exchange acts on tensor generators through the swap of
their source representatives, for arbitrary target objects. -/
theorem post_swap_basisTensor (z : FiberIndex cylinders sectors m) (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶
    Y)
    (s : sectors.rep m ⟶ symmetricLaws.pairObj sectors i j) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.swap X.obj Y.obj)
        (sectors.basisTensor cylinders z (s ≫ symmetricLaws.tensorMap f g)) =
      sectors.basisTensor cylinders z (s ≫ (symmetricLaws.swapSector sectors i j).hom ≫
        symmetricLaws.tensorMap g f) := by
  refine post_basisTensor_of_outKet symmetricLaws sectors (X := symmetricLaws.prod X Y)
    (Y := symmetricLaws.prod Y X)
    (boundaryOps.swap X.obj Y.obj) z (s ≫ symmetricLaws.tensorMap f g)
    (s ≫ (symmetricLaws.swapSector sectors i j).hom ≫ symmetricLaws.tensorMap g f) ?_
  let w := (repHSProjector cylinders sectors m).outKet s
  have hw : (symmetricLaws.pairObj sectors i j).projector (sectors.rep m).obj w = w := s.property.2.1 _ _
  have hf := (repHSProjector cylinders sectors i).outKet_regular f
  have hg := (repHSProjector cylinders sectors j).outKet_regular g
  have hn := KetBoundaryIsos.swap_compose partitionFunction traceFolds symmetricLaws.coherent
    ((repHSProjector cylinders sectors i).outKet f) ((repHSProjector cylinders sectors j).outKet g) w
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj (boundaryOps.swap
    X.obj Y.obj)
      (regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _
        ((repHSProjector cylinders sectors i).outKet f) ((repHSProjector cylinders sectors j).outKet g))
          (sectors.rep m).obj w) =
    regularL partitionFunction traceFolds (disjointUnion.tensor partitionFunction _ _ _ _
      ((repHSProjector cylinders sectors j).outKet g) ((repHSProjector cylinders sectors i).outKet f))
        (sectors.rep m).obj
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj (boundaryOps.swap
        (sectors.rep i).obj (sectors.rep j).obj) w) at hn
  rw [symmetricLaws.regularL_tensorHom hf hg, symmetricLaws.regularL_tensorHom hg hf] at hn
  change symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj (boundaryOps.swap
    X.obj Y.obj)
      ((symmetricLaws.tensorMap f g).val (sectors.rep m).obj w) =
    (symmetricLaws.tensorMap g f).val (sectors.rep m).obj
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (sectors.rep m).obj (boundaryOps.swap
        (sectors.rep i).obj (sectors.rep j).obj)
        ((symmetricLaws.pairObj sectors i j).projector (sectors.rep m).obj w))
  rw [hw]
  exact hn

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
