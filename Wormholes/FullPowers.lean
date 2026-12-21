module

public import Wormholes.PowerTwin
public import Wormholes.PowerDuality

/-!
# Two fixed-source slides in a single diagram system

The first output may already have a trailing dual. The second starts
at an arbitrary positive power. Both moves use the same comparison
and the same operation on the second test.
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


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
variable
  (h : MorphismDiagrams.CrossingLaws symmetricLaws (sectorHSProjector (cylinders := cylinders) sectors i)
    (symmetricLaws.sign twistLaws sectors i))
  (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n))

abbrev fullPowers := (symmetricLaws.joinedPowers sectors twistLaws i (symmetricLaws.powerTwin sectors twistLaws
    i) h T T').matrix cylinders
  (symmetricLaws.integralSectorDimensions sectors) (MorphismDiagrams.sumRes T T')

variable {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector) (resolution :
  sectors.Resolution O)

set_option maxHeartbeats 1200000

theorem fullPowers_slide (n m : ℕ)
    (r : symmetricLaws.prod O (symmetricLaws.dualObj (sectorHSProjector (cylinders := cylinders) sectors i)) ⟶ O)
    (f : O ⟶ symmetricLaws.powerObj sectors i n) (g : O ⟶ symmetricLaws.powerObj sectors i m)
    (a : (Fin n → Fin (sectors.d cylinders i)) → ℂ) (b : (Fin m → Fin (sectors.d cylinders i)) → ℂ)
    (w : Fin (sectors.d cylinders i) → ℂ) :
    (symmetricLaws.fullPowers sectors twistLaws i h T T').Slide (K := resolution.decomposition.Ix cylinders)
      ⟨.inl (n+1), resolution.decomposition.operator cylinders (T (n+1)).decomposition
          (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
            (sectorHSProjector (cylinders := cylinders) sectors i) o (r ≫ f)),
        tensorVector (sectors.d cylinders i) n w a⟩
      ⟨.inl m, resolution.decomposition.operator cylinders (T m).decomposition g, b⟩
      ⟨.inl n, resolution.decomposition.operator cylinders (T n).decomposition f, a⟩
      ⟨.inr m, resolution.decomposition.operator cylinders (T' m).decomposition
        (imageDagger partitionFunction traceFolds r ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          (sectorHSProjector (cylinders := cylinders) sectors i)))),
        productVector b (star w)⟩ := by
  exact (symmetricLaws.joinedPowers_first sectors twistLaws i (symmetricLaws.powerTwin sectors twistLaws i)
    h T T' n m).slide cylinders
    (symmetricLaws.integralSectorDimensions sectors) (MorphismDiagrams.sumRes T T') resolution _ _ _ _ _ _ _ _
    (symmetricLaws.dualizeFirstOutput_comp (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.powerHSProjector sectors i m)
      (sectorHSProjector (cylinders := cylinders) sectors i) o r f g)
    (fun M => transposeFirstFactor_vector (sectors.d cylinders i) n m M a b w)

def dualTensorVector (d n : ℕ) (e : ℂ) (w : Fin d → ℂ) (a : (Fin n → Fin d) × Fin d → ℂ) :
    (Fin (n+1) → Fin d) × Fin d → ℂ :=
  (e • (productVector w a ∘ Equiv.prodAssoc (Fin d) (Fin n → Fin d) (Fin d))) ∘
    (Equiv.prodCongr (Fin.consEquiv (n := n) (fun _ => Fin d)) (Equiv.refl (Fin d))).symm

theorem fullPowers_dual_slide (n m : ℕ)
    (r : symmetricLaws.prod O (symmetricLaws.dualObj (sectorHSProjector (cylinders := cylinders) sectors i)) ⟶ O)
    (f : O ⟶ symmetricLaws.withDual sectors i n) (g : O ⟶ symmetricLaws.powerObj sectors i m)
    (a : (Fin n → Fin (sectors.d cylinders i)) × Fin (sectors.d cylinders i) → ℂ)
    (b : (Fin m → Fin (sectors.d cylinders i)) → ℂ) (w : Fin (sectors.d cylinders i) → ℂ) :
    (symmetricLaws.fullPowers sectors twistLaws i h T T').Slide (K := resolution.decomposition.Ix cylinders)
      ⟨.inr (n+1), resolution.decomposition.operator cylinders (T' (n+1)).decomposition
          (symmetricLaws.raiseDual (symmetricLaws.powerHSProjector sectors i n)
            (sectorHSProjector (cylinders := cylinders) sectors i) o r f),
        dualTensorVector (sectors.d cylinders i) n (symmetricLaws.sign twistLaws sectors i) w a⟩
      ⟨.inl m, resolution.decomposition.operator cylinders (T m).decomposition g,b⟩
      ⟨.inr n, resolution.decomposition.operator cylinders (T' n).decomposition f,a⟩
      ⟨.inr m, resolution.decomposition.operator cylinders (T' m).decomposition
        (imageDagger partitionFunction traceFolds r ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          (sectorHSProjector (cylinders := cylinders) sectors i)))),
        productVector b (star w)⟩ := by
  exact (symmetricLaws.joinedPowers_dualizeFirstOutput sectors twistLaws i (symmetricLaws.powerTwin sectors
    twistLaws i) h T T' n m).slide cylinders
    (symmetricLaws.integralSectorDimensions sectors) (MorphismDiagrams.sumRes T T') resolution _ _ _ _ _ _ _ _
    (symmetricLaws.shiftDual_product (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.powerHSProjector sectors i m)
      (sectorHSProjector (cylinders := cylinders) sectors i) o r f g)
    (fun M => transposeVectorFactor_vector (Fin (sectors.d cylinders i)) (Fin n → Fin (sectors.d cylinders i))
      (Fin m → Fin (sectors.d cylinders i)) (Fin (n+1) → Fin (sectors.d cylinders i))
        (symmetricLaws.sign twistLaws sectors i)
      (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))) h.sq M a b w)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
