module

public import Wormholes.PowerRows

/-!
# The comparison on triples of positive blocks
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

abbrev pairedPowerHSProjector (d : ℕ × ℕ) :=
  symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i d.1)
    (symmetricLaws.powerHSProjector sectors i d.2)

abbrev pairedPowerIx (d : ℕ) (p : ℕ × ℕ) := PowerBasisIndex d p.1 × PowerBasisIndex d p.2

def powerGrid : BlockRows (symmetricLaws.pairedPowerHSProjector sectors i)
    (pairedPowerIx (sectors.d cylinders i))
    symmetricLaws (symmetricLaws.powerHSProjector sectors i) (PowerBasisIndex (sectors.d cylinders i)) :=
  (symmetricLaws.powerRows sectors unitorLaws twistLaws i).change cylinders
    (fun p : ℕ × ℕ × ℕ => (p.1,p.2.2 + p.2.1))
    (fun p => Equiv.prodCongr (Equiv.refl (PowerBasisIndex (sectors.d cylinders i) p.1))
      (wordAppend (sectors.d cylinders i) p.2.1 p.2.2))
    (fun p => symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i p.1)
      (symmetricLaws.pairedPowerHSProjector sectors i p.2))
    (fun p => symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (Iso.refl (symmetricLaws.powerObj sectors i p.1)) (symmetricLaws.powerAppend sectors unitorLaws i p.2.1
        p.2.2))
    (fun p => symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds
      cylinders symmetricLaws.coherent.gluing
      (Iso.refl (symmetricLaws.powerObj sectors i p.1)) (symmetricLaws.powerAppend sectors unitorLaws i p.2.1
        p.2.2)
      (imageDagger_id partitionFunction traceFolds _).symm (symmetricLaws.powerAppend_unitary sectors
        unitorLaws i p.2.1 p.2.2))

theorem powerGrid_mem_iff (a b c d m l : ℕ) (p) :
    p ∈ (symmetricLaws.powerGrid sectors unitorLaws twistLaws i).hom (a,b,m) (c,d,l) ↔
      (p.1.submatrix (Equiv.prodCongr (Equiv.refl (PowerBasisIndex (sectors.d cylinders i) a))
          (wordAppend (sectors.d cylinders i) b m).symm)
        (Equiv.prodCongr (Equiv.refl (PowerBasisIndex (sectors.d cylinders i) c))
          (wordAppend (sectors.d cylinders i) d l).symm),
        symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i c))
          (symmetricLaws.powerAppend sectors unitorLaws i d l).inv ≫ p.2 ≫
          symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i a))
            (symmetricLaws.powerAppend sectors unitorLaws i b m).hom) ∈
            (symmetricLaws.powerRows sectors unitorLaws twistLaws i).hom (a,m+b) (c,l+d) := Iff.rfl


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
