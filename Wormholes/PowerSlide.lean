module

public import Wormholes.MixedPowerCompositeEvaluation
public import Wormholes.DiagramPairings

/-!
# Diagram slide for tests on the positive powers of one sector

For the full family of powers of one sector and their right dual
extensions, the forward and reverse comparisons hold for every diagram. Both sides use
one column space, with no condition on the represented common source.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

variable (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n))
  {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector) (resolution :
    sectors.Resolution O)

theorem mixedPowers_slide (n m : ℕ)
    (h : symmetricLaws.prod O (symmetricLaws.dualObj (sectorHSProjector (cylinders := cylinders) sectors i)) ⟶ O)
    (f : O ⟶ symmetricLaws.powerObj sectors i n) (g : O ⟶ symmetricLaws.powerObj sectors i m)
    (a : (Fin n → Fin (sectors.d cylinders i)) → ℂ) (b : (Fin m → Fin (sectors.d cylinders i)) → ℂ)
    (w : Fin (sectors.d cylinders i) → ℂ) :
    (symmetricLaws.mixedPowers sectors twistLaws i T T').Slide (K := resolution.decomposition.Ix cylinders)
      ⟨.inl (n+1), resolution.decomposition.operator cylinders (T (n+1)).decomposition
          (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
            (sectorHSProjector (cylinders := cylinders) sectors i) o (h ≫ f)),
        tensorVector (sectors.d cylinders i) n w a⟩
      ⟨.inl m, resolution.decomposition.operator cylinders (T m).decomposition g, b⟩
      ⟨.inl n, resolution.decomposition.operator cylinders (T n).decomposition f, a⟩
      ⟨.inr m, resolution.decomposition.operator cylinders (T' m).decomposition
        (imageDagger partitionFunction traceFolds h ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          (sectorHSProjector (cylinders := cylinders) sectors i)))),
        productVector b (star w)⟩ := by
  exact (symmetricLaws.mixedPowers sectors twistLaws i T T').slide_of_preservesPairing _ _ _ _
    (transposeFirstFactor (sectors.d cylinders i) n m)
    (symmetricLaws.mixedPowers_forward sectors twistLaws i T T' n m)
    (symmetricLaws.mixedPowers_backward sectors twistLaws i T T' n m)
    (transposeFirstFactor_pairing (sectors.d cylinders i) n m)
    (fun M => transposeFirstFactor_vector (sectors.d cylinders i) n m M a b w)
    (symmetricLaws.mixedPowers_transfer_product sectors twistLaws i T T' n m o resolution h f g)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
