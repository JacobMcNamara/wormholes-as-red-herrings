module

public import Wormholes.PowerGridLaws
public import Wormholes.SweepDiagram
public import Wormholes.WordBlockGrid
public import Wormholes.BlockParity

/-!
# Comparing the positive prefixes of all lengths simultaneously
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

theorem powerGrid_swap (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction)
    (traceFolds := traceFolds) unitorLaws)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) (a b m : ℕ) :
    (powerSign (symmetricLaws.sign twistLaws sectors i) a b • matrixHeadSwap (PowerBasisIndex
      (sectors.d cylinders i) a)
      (PowerBasisIndex (sectors.d cylinders i) b) (PowerBasisIndex (sectors.d cylinders i) m),
      (symmetricLaws.headSwap (symmetricLaws.powerHSProjector sectors i a)
        (symmetricLaws.powerHSProjector sectors i b)
        (symmetricLaws.powerHSProjector sectors i m)).hom) ∈
      (symmetricLaws.powerGrid sectors unitorLaws twistLaws i).hom (b,a,m) (a,b,m) := by
  rw [symmetricLaws.powerGrid_mem_iff, symmetricLaws.powerRows_mem_iff]
  dsimp only [powerSign]
  rw [blockSwap_reindex]
  simp only [Category.assoc]
  exact symmetricLaws.powerFamily_blockSweep sectors unitorLaws twistLaws i h hi a b m

set_option maxHeartbeats 1000000 in
def powerBlockFront (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) unitorLaws)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B)) :
    BlockFront symmetricLaws (symmetricLaws.powerHSProjector sectors i)
      (PowerBasisIndex (sectors.d cylinders i)) (symmetricLaws.powerRows sectors unitorLaws twistLaws i)
      (powerSign (symmetricLaws.sign twistLaws sectors i)) where
  system := symmetricLaws.powerGrid sectors unitorLaws twistLaws i
  pad := by
    intro c a b p hp
    have he := symmetricLaws.powerGrid_pad sectors unitorLaws twistLaws i c p hp
    have hall (d : DecidableEq (PowerBasisIndex (sectors.d cylinders i) c)) :
        ((1 : Matrix (PowerBasisIndex (sectors.d cylinders i) c) (PowerBasisIndex (sectors.d cylinders i)
          c) ℂ) ⊗ₖ p.1,
          symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i c)) p.2) ∈
          (symmetricLaws.powerGrid sectors unitorLaws twistLaws i).hom (c,a) (c,b) := by
      have heq : d = (by clear d; infer_instance : DecidableEq (PowerBasisIndex (sectors.d cylinders i) c)) :=
        Subsingleton.elim _ _
      subst d
      exact he
    exact hall (Classical.typeDecidableEq _)
  close := fun c {_ _} p hp => symmetricLaws.powerGrid_close sectors unitorLaws twistLaws i c p hp
  swap := symmetricLaws.powerGrid_swap sectors unitorLaws twistLaws i h hi


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
