module

public import Wormholes.MixedPowerDiagrams
public import Wormholes.RowsEvaluation

/-!
# A single positive-power evaluation computes every mixed entry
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
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


variable (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ d, sectors.Resolution (symmetricLaws.mixedPower sectors i d))

open MorphismDiagrams

def positiveOfMixed (a b m l : ℕ) (f : symmetricLaws.mixedPower sectors i (a,l) ⟶
    symmetricLaws.mixedPower sectors i (b,m)) :
    symmetricLaws.powerObj sectors i (l+b) ⟶ symmetricLaws.powerObj sectors i (m+a) :=
  (symmetricLaws.powerAppend sectors unitorLaws i b l).inv ≫
    symmetricLaws.undoPartialTransposeBetween (symmetricLaws.powerHSProjector sectors i l)
      (symmetricLaws.powerHSProjector sectors i m) (symmetricLaws.powerHSProjector sectors i a)
      (symmetricLaws.powerHSProjector sectors i b) f ≫ (symmetricLaws.powerAppend sectors unitorLaws i a m).hom

set_option maxHeartbeats 1300000 in
theorem mixedPowerDiagrams_eval (a b m l : ℕ) (f : symmetricLaws.mixedPower sectors i (a,l) ⟶
    symmetricLaws.mixedPower sectors i (b,m)) :
    (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T' (b,m) (a,l) f =
      (symmetricLaws.sign twistLaws sectors i ^ (a*b)) •
      matrixPartialTransposeBetween (PowerBasisIndex (sectors.d cylinders i) l)
        (PowerBasisIndex (sectors.d cylinders i) m)
        (PowerBasisIndex (sectors.d cylinders i) a) (PowerBasisIndex (sectors.d cylinders i) b)
        (((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
          (symmetricLaws.integralSectorDimensions sectors) T (m+a) (l+b)
          (symmetricLaws.positiveOfMixed sectors unitorLaws i a b m l f)).submatrix
            (wordAppend (sectors.d cylinders i) a m) (wordAppend (sectors.d cylinders i) b l)) := by
  have he := (symmetricLaws.powerBlockFront sectors unitorLaws twistLaws i
    (symmetricLaws.headCoherence_of_hexagon unitorLaws tri hp hh)
    hi).mixedDiagrams_eval_any (powerBlockLaws symmetricLaws sectors twistLaws i hi hc hp)
      (symmetricLaws.integralSectorDimensions sectors)
      (symmetricLaws.powerRowsResolution sectors i) T' a b m l f
  rw [symmetricLaws.powerRows_eval sectors unitorLaws twistLaws i T (symmetricLaws.powerRowsResolution sectors
    i)] at he
  exact he

theorem mixedPowerDiagrams_entry (a b m l : ℕ) (f : symmetricLaws.mixedPower sectors i (a,l) ⟶
    symmetricLaws.mixedPower sectors i (b,m))
    (y : PowerBasisIndex (sectors.d cylinders i) m) (r : PowerBasisIndex (sectors.d cylinders i) b)
    (x : PowerBasisIndex (sectors.d cylinders i) l) (q : PowerBasisIndex (sectors.d cylinders i) a) :
    (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws i tri hi hc hp hh).eval cylinders
      (symmetricLaws.integralSectorDimensions sectors) T'
      (b,m) (a,l) f (y,r) (x,q) =
      symmetricLaws.sign twistLaws sectors i ^ (a*b) * (symmetricLaws.powerFamilyDiagrams sectors twistLaws
        i).eval cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (m+a) (l+b) (symmetricLaws.positiveOfMixed sectors unitorLaws i a b m l f)
        (wordAppend (sectors.d cylinders i) a m (q,y)) (wordAppend (sectors.d cylinders i) b l (r,x)) := by
  rw [symmetricLaws.mixedPowerDiagrams_eval sectors unitorLaws twistLaws i tri hi hc hp hh T]
  rfl


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
