module

public import Wormholes.FusionIsos
public import Wormholes.TensorWordNaturality

/-!
# Projection objects on tensor powers

The family of projections is defined on the same right-associated
boundaries as tensor words, including the empty boundary in degree zero.
Regularity gives a finite resolution at every degree.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index)

/-- The product projection on the geometric boundary of a tensor word. -/
def powerFamily : (n : ℕ) →
    bordisms.LeftFamily partitionFunction (disjointUnion.powerObj spatial (sectors.rep i).obj n)
      (disjointUnion.powerObj spatial (sectors.rep i).obj n)
  | 0 => (identityProjector partitionFunction traceFolds spatial.empty).projector
  | n+1 => symmetricLaws.ketBoundaryIsos.partialComposition.product partitionFunction (sectors.rep i).projector
      (powerFamily n)

/-- The tensor power, retaining the empty boundary at the right end. -/
def powerObj (n : ℕ) : ProjectorImage bordisms partitionFunction traceFolds where
  obj := disjointUnion.powerObj spatial (sectors.rep i).obj n
  projector := symmetricLaws.powerFamily sectors i n
  isProjector := by
    induction n with
    | zero => exact (identityProjector partitionFunction traceFolds spatial.empty).isProjector
    | succ n ih =>
      exact symmetricLaws.ketBoundaryIsos.partialComposition.product_isProjector partitionFunction traceFolds
        cylinders symmetricLaws.coherent.gluing
        (sectors.rep i).isProjector ih

@[simp] theorem powerObj_obj (n : ℕ) :
    (symmetricLaws.powerObj sectors i n).obj = disjointUnion.powerObj spatial (sectors.rep i).obj n := rfl

theorem powerObj_zero : symmetricLaws.powerObj sectors i 0 = identityProjector partitionFunction traceFolds
    spatial.empty := rfl

theorem powerObj_succ (n : ℕ) :
    symmetricLaws.powerObj sectors i (n+1) = symmetricLaws.prod (sectors.rep i)
      (symmetricLaws.powerObj sectors i n) := rfl

/-- Tensoring a regular representative gives a representative at every degree. -/
theorem powerRegular (n : ℕ) (a : bordisms.HSHom partitionFunction (sectors.rep i).obj (sectors.rep i).obj)
    (ha : regularL partitionFunction traceFolds a = (sectors.rep i).projector) :
    regularL partitionFunction traceFolds (disjointUnion.tensorPower spatial a n) =
      (symmetricLaws.powerObj sectors i n).projector := by
  induction n with
  | zero => exact (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial).eq
  | succ n ih =>
    exact symmetricLaws.ketBoundaryIsos.partialComposition.product_represented partitionFunction traceFolds
      symmetricLaws.coherent.gluing a
      (disjointUnion.tensorPower spatial a n) ha ih

def powerHSProjector (n : ℕ) : (symmetricLaws.powerObj sectors i n).HSProjector :=
  let w := (sectors.rep i).hsProjector cylinders (sectors.minimal i)
  ⟨disjointUnion.tensorPower spatial w.ket n, symmetricLaws.powerRegular sectors i n w.ket w.eq⟩

def powerResolution (n : ℕ) : sectors.Resolution (symmetricLaws.powerObj sectors i n) :=
  Classical.choice (sectors.exists_resolution _ _ (symmetricLaws.powerHSProjector sectors i n).eq)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
