module

public import Wormholes.FoldTransfer

/-!
# Recovering the entries of the matrices by evaluation at degree zero

Use the identity of the tensor unit and 1 ∈ ℂ as the degree-zero
test. Pairing `preparedTest` against this test in the positive
kernel gives the specified matrix entry (`identityTest_kernel_entry`).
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

variable {ι : Type*} {I : ι → Type} {B : ι → Type*}
  [∀ i, Fintype (I i)] [∀ i, Group (B i)]
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {M : ∀ i, MatrixAction (B i) (I i)}
  (a : ∀ i, (X i).TracedAction (M i))
  (T : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj (a i).hsProjector)))
  (resolution : sectors.Resolution (identityProjector partitionFunction traceFolds spatial.empty))

abbrev FoldTest :=
  MatrixTest (withTarget Unit (fun i => I i × I i))
    (withTarget (resolution.decomposition.Ix cylinders) (fun i => (T i).decomposition.Ix cylinders))
      (resolution.decomposition.Ix cylinders)

def identityTest : symmetricLaws.FoldTest sectors a T resolution where
  label := none
  matrix := (1 : Matrix (resolution.decomposition.Ix cylinders) (resolution.decomposition.Ix cylinders) ℂ)
  vector := fun _ => 1

def preparedTest (i : ι) (f : symmetricLaws.prepared (a i).hsProjector (X i)) (r c : I i) :
    symmetricLaws.FoldTest sectors a T resolution where
  label := some i
  matrix := resolution.decomposition.operator cylinders (T i).decomposition f
  vector := (fun j : I i × I i => if j = (r,c) then 1 else 0)

theorem identityTest_normalized :
    (symmetricLaws.identityTest sectors a T resolution).matrix * (symmetricLaws.identityTest sectors a T
      resolution).matrixᴴ =
      (1 : Matrix (resolution.decomposition.Ix cylinders) (resolution.decomposition.Ix cylinders) ℂ) ∧
    star (symmetricLaws.identityTest sectors a T resolution).vector ⬝ᵥ (symmetricLaws.identityTest sectors
      a T resolution).vector = 1 := by
  constructor
  · exact (show (1 : Matrix (resolution.decomposition.Ix cylinders) (resolution.decomposition.Ix cylinders) ℂ) *
        (1 : Matrix (resolution.decomposition.Ix cylinders) (resolution.decomposition.Ix cylinders) ℂ)ᴴ =
          1 by simp)
  · change star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ (fun _ => 1) = 1
    simp [dotProduct]

theorem identityTest_kernel_entry (i : ι) (resolution' : sectors.Resolution (X i))
    (f : X i ⟶ X i) (r c : I i) :
    (symmetricLaws.degreeZeroDiagrams sectors a T resolution).kernel
      (symmetricLaws.preparedTest sectors a T resolution i (symmetricLaws.ketMorphism (a i).hsProjector
        (a i).hsProjector f) r c)
      (symmetricLaws.identityTest sectors a T resolution) =
    ((a i).character cylinders resolution' (symmetricLaws.integralSectorDimensions sectors)).transfer
      (resolution'.decomposition.operator cylinders resolution'.decomposition f) r c := by
  let m := resolution.decomposition.operator cylinders (T i).decomposition (symmetricLaws.ketMorphism
    (a i).hsProjector (a i).hsProjector f)
  let q := ((a i).character cylinders resolution' (symmetricLaws.integralSectorDimensions sectors)).transfer
    (resolution'.decomposition.operator cylinders resolution'.decomposition f)
  let z : I i × I i → ℂ := fun j => if j = (r,c) then 1 else 0
  change star z ⬝ᵥ ((symmetricLaws.degreeZeroDiagrams sectors a T resolution).transfer (some i) none
    (m * (1 : Matrix (resolution.decomposition.Ix cylinders) (resolution.decomposition.Ix cylinders)
      ℂ)ᴴ)).mulVec (fun _ : Unit => 1) = _
  have he : (symmetricLaws.degreeZeroDiagrams sectors a T resolution).transfer (some i) none m = matrixKet q :=
    symmetricLaws.degreeZero_transfer_ket sectors a T resolution i resolution' f
  rw [Matrix.conjTranspose_one, Matrix.mul_one, he]
  change star z ⬝ᵥ (matrixKet q).mulVec (fun _ => 1) = q r c
  simp [z, dotProduct, Matrix.mulVec, matrixKet]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
