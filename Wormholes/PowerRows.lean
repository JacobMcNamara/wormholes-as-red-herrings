module

public import Wormholes.PowerAppend
public import Wormholes.MorphismChange
public import Wormholes.BlockFront
public import Wormholes.PowerFamily
public import Wormholes.WordAppendLaws

/-!
# Positive diagrams on the product of two arbitrary powers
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


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

open MorphismDiagrams

def powerRows : BlockRows (symmetricLaws.powerHSProjector sectors i) (PowerBasisIndex (sectors.d cylinders i))
    symmetricLaws (symmetricLaws.powerHSProjector sectors i) (PowerBasisIndex (sectors.d cylinders i)) :=
  (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).change cylinders (fun p : ℕ × ℕ => p.2 + p.1)
    (fun p => wordAppend (sectors.d cylinders i) p.1 p.2)
    (fun p => symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i p.1)
      (symmetricLaws.powerHSProjector sectors i p.2))
    (fun p => symmetricLaws.powerAppend sectors unitorLaws i p.1 p.2)
    (fun p => symmetricLaws.powerAppend_unitary sectors unitorLaws i p.1 p.2)

theorem powerRows_mem_iff (a b m l : ℕ) (p) :
    p ∈ (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom (a,m) (b,l) ↔
      (p.1.submatrix (wordAppend (sectors.d cylinders i) a m).symm (wordAppend (sectors.d cylinders i) b l).symm,
        (symmetricLaws.powerAppend sectors unitorLaws i b l).inv ≫ p.2 ≫
          (symmetricLaws.powerAppend sectors unitorLaws i a m).hom) ∈
          (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+a) (l+b) := Iff.rfl


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
