module

public import Wormholes.DegreeZeroEntries
public import Wormholes.TensorTransfer

/-!
# UniversalAtEmpty entries of independent tensor factors

The positive kernel at a product preparation is an ordinary product
of transferred coefficients. This applies to the product of arbitrary
traced actions, including permutation actions of different sectors.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open Matrix
open scoped Kronecker

variable {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  {B C : Type*} {I J : Type} [Group B] [Group C] [Fintype I] [Fintype J]
  {M : MatrixAction B I} {N : MatrixAction C J}
  (a : X.TracedAction M) (b : Y.TracedAction N)
  (resolution₁ : sectors.Resolution X) (resolution₂ : sectors.Resolution Y)
  (resolution₃ : sectors.Resolution (symmetricLaws.prod (symmetricLaws.prod X Y) (symmetricLaws.dualObj
    (symmetricLaws.tensorTraced a b).hsProjector)))
  (resolution₄ : sectors.Resolution (identityProjector partitionFunction traceFolds spatial.empty))

theorem identityTest_kernel_tensor (f : X ⟶ X) (g : Y ⟶ Y) (i j : I) (k l : J) :
    let c := fun _ : Unit => symmetricLaws.tensorTraced a b
    let e := fun _ : Unit => resolution₃
    let z := (symmetricLaws.tensorTraced a b).hsProjector
    (symmetricLaws.degreeZeroDiagrams sectors c e resolution₄).kernel
      (symmetricLaws.preparedTest sectors c e resolution₄ () (symmetricLaws.ketMorphism z z
        (symmetricLaws.tensorMap f g)) (i,k) (j,l))
      (symmetricLaws.identityTest sectors c e resolution₄) =
      symmetricLaws.actionTransfer sectors a resolution₁ f i j * symmetricLaws.actionTransfer sectors b
        resolution₂ g k l := by
  let A := (symmetricLaws.tensorTraced a b).resolution sectors
  have he := symmetricLaws.identityTest_kernel_entry sectors (fun _ : Unit => symmetricLaws.tensorTraced a b)
    (fun _ => resolution₃) resolution₄ () A (symmetricLaws.tensorMap f g) (i,k) (j,l)
  exact he.trans (congrArg (fun m : Matrix (I × J) (I × J) ℂ => m (i,k) (j,l))
    (symmetricLaws.actionTransfer_tensor sectors a b resolution₁ resolution₂ A f g))

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
