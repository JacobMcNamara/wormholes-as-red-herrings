module

public import Wormholes.FiberDensity
public import Wormholes.TensoratorComponents

/-!
# The tensorator on elementary tensors in (9.10)

Given f ∶ μ → X, g ∶ ν → Y and a summand p of type ρ in μ ⊔ ν,
form the composite (f ⊔ g) ∘ iₚ ∶ ρ → X ⊔ Y. In the decomposition
(8.14), this specifies the component of the fusion belonging to p.
The tensorator acts on the remaining two factors by (9.11).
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

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)
local notation "Out" => sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
  symmetricLaws.coherent.gluing

/-- The vector ((f ⊔ g) ∘ iₚ) ⊗ e_z indexed by the row (p,z). -/
def fusionSummandVector (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (r : Out i j) :
    sectors.extendedHilbert cylinders (disjointUnion.obj X.obj Y.obj) :=
  sectors.basisTensor cylinders r.2 ((symmetricLaws.resolution sectors i j).incl r.1 ≫
    symmetricLaws.tensorMap f g)

/-- The tensor product of f ⊗ eₐ and g ⊗ e_b, computed by (9.11). -/
def tensoratorOnBasis (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
    (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) :
    sectors.extendedHilbert cylinders (disjointUnion.obj X.obj Y.obj) :=
  ∑ r : Out i j, (symmetricLaws.entryIndex sectors i j r.1 r.2 a b).eval tensorators •
    symmetricLaws.fusionSummandVector sectors f g r

def tensorBasic (A B : Obj) (x : sectors.BasisTensorIndex cylinders A)
    (y : sectors.BasisTensorIndex cylinders B) :
    sectors.extendedHilbert cylinders (disjointUnion.obj A B) :=
  symmetricLaws.tensoratorOnBasis sectors tensorators x.2.1 y.2.1 x.2.2 y.2.2

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
