module

public import Wormholes.BUReindexNatural
public import Wormholes.BUTensorUnitGeometry

/-!
# Inserting the empty boundary in a Hilbert sum

Both insertions are unitary reindexings. The geometric unit laws imply
their naturality for every morphism of the category of Hilbert sums.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (X : BUSum.{w} bordisms partitionFunction traceFolds)

/-- The tensor unit is the one-term sum on the empty boundary. -/
abbrev tensorUnit (spatial : bordisms.SpatialData) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) :
    BUSum.{w} bordisms partitionFunction traceFolds :=
  singleton (⟨spatial.empty⟩ : CBUvN bordisms partitionFunction traceFolds)

/-- Insert an empty boundary on the left of every summand. -/
def insertL : X ⟶ tensor disjointUnion (tensorUnit spatial partitionFunction traceFolds) X :=
  reindex (X := X) (Y := tensor disjointUnion (tensorUnit spatial partitionFunction traceFolds) X) symmetricLaws
    (Equiv.punitProd X.Index) (fun j => boundaryOps.unitL (X.summand j.2))

/-- Insert an empty boundary on the right of every summand. -/
def insertR : X ⟶ tensor disjointUnion X (tensorUnit spatial partitionFunction traceFolds) :=
  reindex (X := X) (Y := tensor disjointUnion X (tensorUnit spatial partitionFunction traceFolds)) symmetricLaws
    (Equiv.prodPUnit X.Index) (fun j => boundaryOps.unitR (X.summand j.1))

@[simp] theorem insertL_dagger : insertL symmetricLaws X ≫ dagger (insertL symmetricLaws X) = 𝟙 X := by
  unfold insertL
  apply reindex_dagger

@[simp] theorem dagger_insertL :
    dagger (insertL symmetricLaws X) ≫ insertL symmetricLaws X = 𝟙 (tensor disjointUnion (tensorUnit spatial
      partitionFunction traceFolds) X) := by
  unfold insertL
  apply dagger_reindex

@[simp] theorem insertR_dagger : insertR symmetricLaws X ≫ dagger (insertR symmetricLaws X) = 𝟙 X := by
  unfold insertR
  apply reindex_dagger

@[simp] theorem dagger_insertR :
    dagger (insertR symmetricLaws X) ≫ insertR symmetricLaws X = 𝟙 (tensor disjointUnion X
      (tensorUnit spatial partitionFunction traceFolds)) := by
  unfold insertR
  apply dagger_reindex

theorem component_id_self (i : X.Index) :
    component (𝟙 X) i i = 𝟙 (X.summandObject i) := by
  classical
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [component, entry_apply, id_apply, lp.single_apply_self]
  rfl

variable {X} {Y : BUSum.{w} bordisms partitionFunction traceFolds} (unitorLaws : boundaryOps.UnitorLaws)

include unitorLaws

theorem insertL_natural (f : X ⟶ Y) :
    f ≫ insertL symmetricLaws Y = insertL symmetricLaws X ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing (𝟙
        (tensorUnit spatial partitionFunction traceFolds)) f := by
  unfold insertL
  apply reindex_natural
  rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩
  rw [component_tensorMap, component_id_self]
  exact CBU.vNTensorMap_unitL symmetricLaws unitorLaws partitionFunction traceFolds (component f i j)

theorem insertR_natural (f : X ⟶ Y) :
    f ≫ insertR symmetricLaws Y = insertR symmetricLaws X ≫
      tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing f
        (𝟙 (tensorUnit spatial partitionFunction traceFolds)) := by
  unfold insertR
  apply reindex_natural
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  rw [component_tensorMap, component_id_self]
  exact CBU.vNTensorMap_unitR symmetricLaws unitorLaws partitionFunction traceFolds (component f i j)

end Wormholes.TracePairingData.BUSum
