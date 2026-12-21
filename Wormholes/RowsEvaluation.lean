module

public import Wormholes.PowerGrid
public import Wormholes.ChangeEvaluation

/-!
# Recovering the evaluation of a block map from the single power family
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

def powerRowsResolution (d : ℕ × ℕ) :
    sectors.Resolution (symmetricLaws.prod (symmetricLaws.powerObj sectors i d.1)
      (symmetricLaws.powerObj sectors i d.2)) :=
  Classical.choice (sectors.exists_resolution _ _ (symmetricLaws.pairedPowerHSProjector sectors i d).eq)

set_option maxHeartbeats 1100000 in
theorem powerRows_eval (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
    (T' : ∀ d : ℕ × ℕ, sectors.Resolution (symmetricLaws.prod (symmetricLaws.powerObj sectors i d.1)
      (symmetricLaws.powerObj sectors i d.2)))
    (a b m l : ℕ)
    (f : symmetricLaws.prod (symmetricLaws.powerObj sectors i b) (symmetricLaws.powerObj sectors i l) ⟶
      symmetricLaws.prod (symmetricLaws.powerObj sectors i a) (symmetricLaws.powerObj sectors i m)) :
    (symmetricLaws.powerRows sectors unitorLaws twistLaws i).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T' (a,m) (b,l) f =
      ((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T (m+a) (l+b)
        ((symmetricLaws.powerAppend sectors unitorLaws i b l).inv ≫ f ≫
          (symmetricLaws.powerAppend sectors unitorLaws i a m).hom)).submatrix
          (wordAppend (sectors.d cylinders i) a m) (wordAppend (sectors.d cylinders i) b l) := by
  exact (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval_change cylinders (fun p : ℕ × ℕ => p.2 +
    p.1)
    (fun p => wordAppend (sectors.d cylinders i) p.1 p.2)
    (fun p => symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i p.1)
      (symmetricLaws.powerHSProjector sectors i p.2))
    (fun p => symmetricLaws.powerAppend sectors unitorLaws i p.1 p.2)
    (fun p => symmetricLaws.powerAppend_unitary sectors unitorLaws i p.1 p.2)
    (symmetricLaws.integralSectorDimensions sectors) T T' (a,m) (b,l) f


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
