module

public import Wormholes.DualizeFirstOutputFixedDomain

/-!
# Adjoint operations on tests for the same source

For the full family of powers of one sector and their right dual
extensions, this gives an adjoint pair on all supported amplitudes
with positive target labels. Both sides use one column space.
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
  {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector) (resolution₀ :
    sectors.Resolution O)

theorem mixedPowers_fixed (n m : ℕ)
    (h : symmetricLaws.prod O (symmetricLaws.dualObj (sectorHSProjector (cylinders := cylinders) sectors i)) ⟶ O)
    (f : O ⟶ symmetricLaws.powerObj sectors i n) (g : O ⟶ symmetricLaws.powerObj sectors i m)
    (a : (Fin n → Fin (sectors.d cylinders i)) → ℂ) (b : (Fin m → Fin (sectors.d cylinders i)) → ℂ)
    (w : Fin (sectors.d cylinders i) → ℂ) :
    (symmetricLaws.mixedPowers sectors twistLaws i T T').kernel (K := resolution₀.decomposition.Ix cylinders)
      ⟨.inl (n+1), resolution₀.decomposition.operator cylinders (T (n+1)).decomposition
          (symmetricLaws.undoDualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
            (sectorHSProjector (cylinders := cylinders) sectors i) o (h ≫ f)),
        tensorVector (sectors.d cylinders i) n w a⟩
      ⟨.inl m, resolution₀.decomposition.operator cylinders (T m).decomposition g, b⟩ =
    (symmetricLaws.mixedPowers sectors twistLaws i T T').kernel (K := resolution₀.decomposition.Ix cylinders)
      ⟨.inl n, resolution₀.decomposition.operator cylinders (T n).decomposition f, a⟩
      ⟨.inr m, resolution₀.decomposition.operator cylinders (T' m).decomposition
        (imageDagger partitionFunction traceFolds h ≫ symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj
          (sectorHSProjector (cylinders := cylinders) sectors i)))),
        productVector b (star w)⟩ := by
  let v := sectorHSProjector (cylinders := cylinders) sectors i
  let resolution' : sectors.Resolution (symmetricLaws.prod O (symmetricLaws.dualObj v)) :=
    Classical.choice (sectors.exists_resolution _ _ (symmetricLaws.prodHSProjector o
      (symmetricLaws.dualHSProjector v)).eq)
  refine (symmetricLaws.mixedPowers_kernel sectors twistLaws i T T' n m o resolution₀ resolution' _ g a b
    w).trans ?_
  rw [symmetricLaws.dualizeFirstOutput_undoDualizeFirstOutput]
  exact congrArg (fun M => star a ⬝ᵥ
    ((symmetricLaws.mixedPowers sectors twistLaws i T T').transfer (.inl n) (.inr m) M).mulVec
      (productVector b (star w))) (symmetricLaws.fixed_source_product v sectors (T n)
        (T' m) resolution₀ resolution' h f g)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
