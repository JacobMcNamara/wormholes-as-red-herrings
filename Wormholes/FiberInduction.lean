module

public import Wormholes.FiberDensity

/-!
# Continuous linear identities checked on single arrows
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- A closed linear property of states follows from its values on single arrows. -/
@[elab_as_elim] theorem fiber_induction {p : sectors.extendedHilbert cylinders A → Prop}
    (hclosed : IsClosed {x | p x})
    (hzero : p 0)
    (hadd : ∀ x y, p x → p y → p (x+y))
    (hsmul : ∀ c : ℂ, ∀ x, p x → p (c • x))
    (hbasic : ∀ d, p (sectors.basic cylinders A d))
    (x : sectors.extendedHilbert cylinders A) : p x := by
  have hx := (Submodule.dense_iff_topologicalClosure_eq_top.mpr (sectors.basic_dense cylinders A)) x
  refine closure_minimal ?_ hclosed hx
  intro y hy
  change y ∈ Submodule.span ℂ (Set.range (sectors.basic cylinders A)) at hy
  change p y
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,rfl⟩ := hy
    exact hbasic d
  | zero => exact hzero
  | add y z _ _ hy hz => exact hadd y z hy hz
  | smul c y _ hy => exact hsmul c y hy

end SectorRepresentatives
end Wormholes.TracePairingData
