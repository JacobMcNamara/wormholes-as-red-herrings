module

public import Wormholes.MixedCharacter

/-!
# Positive comparisons on tests of finite families of tensor powers

The columns and probes in this result are arbitrary. The action used
on the source side comes from projecting the geometric permutations.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes.CommonCharacter

variable {G E C : Type*} [Group G] [Fintype E] [Fintype C]
  {L : G → Matrix E E ℂ} {R : G → Matrix C C ℂ} (h : CommonCharacter L R)

theorem transfer_gram {J K : Type*} [Fintype J] [Fintype K]
    (M : J → Matrix C K ℂ) (v : J → E → ℂ) :
    (Matrix.of (fun i j =>
      (star (v i) ⬝ᵥ (h.transfer (M i * (M j)ᴴ)).mulVec (v j)).re)).PosSemidef :=
  h.diagrams.real_kernel_positive (K := K) (fun i : J => ⟨(),M i,v i⟩)

end Wormholes.CommonCharacter

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) {J : Type*} [Fintype J] (f : J → sectors.Index) (n : J → ℕ)

theorem mixedTransfer_gram {Y K : Type*} [Fintype Y] [Fintype K]
    (M : Y → Matrix (∀ a, symmetricLaws.PowerIx sectors (f a) (n a)) K ℂ)
    (v : Y → (∀ a, Fin (n a) → Fin (sectors.d cylinders (f a))) → ℂ) :
    (Matrix.of (fun i j =>
      (star (v i) ⬝ᵥ (symmetricLaws.mixedTransfer sectors twistLaws f n (M i * (M j)ᴴ)).mulVec
        (v j)).re)).PosSemidef :=
  (symmetricLaws.mixedCharacter sectors twistLaws f n).transfer_gram M v

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
