module

public import Wormholes.KernelOriginal
public import Wormholes.PowerPrefix
public import Wormholes.RowEvaluation
public import Wormholes.TensorBasisPairing

/-!
# A single positive comparison for all powers and one dual factor

The shift of a leading letter takes place inside the extended diagram
system itself. The common source on the right gains the dual factor.
Neither degree nor the source of the two maps is restricted.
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

abbrev sectorHSProjector := (sectors.rep i).hsProjector cylinders (sectors.minimal i)

include symmetricLaws in
theorem sectorHSProjector_inner :
    inner ℂ (sectorHSProjector (cylinders := cylinders) sectors i).ket (sectorHSProjector (cylinders :=
      cylinders) sectors i).ket =
      (Fintype.card (Fin (sectors.d cylinders i)) : ℂ) := by
  rw [Fintype.card_fin]
  exact sectors.repHSProjector_inner cylinders (symmetricLaws.integralSectorDimensions sectors) i

abbrev withDual (m : ℕ) :=
  symmetricLaws.prod (symmetricLaws.powerObj sectors i m) (symmetricLaws.dualObj (sectorHSProjector
    (cylinders := cylinders) sectors i))

variable (T : ∀ n, sectors.Resolution (symmetricLaws.powerObj sectors i n))
  (T' : ∀ n, sectors.Resolution (symmetricLaws.withDual sectors i n))

abbrev mixedPowers :=
  (symmetricLaws.powerPrefix sectors twistLaws i).leading.diagrams (symmetricLaws.sectorHSProjector_inner
    sectors i) sectors T T'

theorem mixedPowers_evaluates (n m : ℕ) (f : symmetricLaws.powerObj sectors i m ⟶
    symmetricLaws.powerObj sectors i (n+1)) :
    MatrixMorphismPair.Evaluates (symmetricLaws.powerHSProjector sectors i m)
      ((symmetricLaws.powerPrefix sectors twistLaws i).leading.hom n m) f
      (((symmetricLaws.powerFamilyDiagrams sectors twistLaws i).eval cylinders
        (symmetricLaws.integralSectorDimensions sectors) T (n+1) m f).submatrix
        (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))) id) := by
  have h := (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).evaluates cylinders
    (symmetricLaws.integralSectorDimensions sectors) T (n+1) m f
  exact h.rows (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))) (fun _ => Iff.rfl)

theorem mixedPowers_kernel (n m : ℕ) {O : ProjectorImage bordisms partitionFunction traceFolds}
    (o : O.HSProjector)
    (resolution₀ : sectors.Resolution O) (resolution' : sectors.Resolution (symmetricLaws.prod O
      (symmetricLaws.dualObj (sectorHSProjector (cylinders := cylinders) sectors i))))
    (f : O ⟶ symmetricLaws.powerObj sectors i (n+1)) (g : O ⟶ symmetricLaws.powerObj sectors i m)
    (a : (Fin n → Fin (sectors.d cylinders i)) → ℂ) (b : (Fin m → Fin (sectors.d cylinders i)) → ℂ)
    (w : Fin (sectors.d cylinders i) → ℂ) :
    (symmetricLaws.mixedPowers sectors twistLaws i T T').kernel (K := resolution₀.decomposition.Ix cylinders)
      ⟨.inl (n+1), resolution₀.decomposition.operator cylinders (T (n+1)).decomposition f,
        tensorVector (sectors.d cylinders i) n w a⟩
      ⟨.inl m, resolution₀.decomposition.operator cylinders (T m).decomposition g, b⟩ =
    (symmetricLaws.mixedPowers sectors twistLaws i T T').kernel (K := resolution'.decomposition.Ix cylinders)
      ⟨.inl n, resolution'.decomposition.operator cylinders (T n).decomposition
        (symmetricLaws.dualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
          (sectorHSProjector (cylinders := cylinders) sectors i) o f), a⟩
      ⟨.inr m, resolution'.decomposition.operator cylinders (T' m).decomposition
        (symmetricLaws.tensorMap g (𝟙 (symmetricLaws.dualObj (sectorHSProjector (cylinders :=
          cylinders) sectors i)))), productVector b (star w)⟩ := by
  refine ((symmetricLaws.powerPrefix sectors twistLaws i).leading.kernel_old
    (symmetricLaws.sectorHSProjector_inner sectors i) sectors T T'
    (n+1) m resolution₀ f g (tensorVector (sectors.d cylinders i) n w a) b).trans ?_
  let e := Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))
  rw [rows_vector e]
  have hw : tensorVector (sectors.d cylinders i) n w a ∘ e = productVector w a := by
    funext z
    exact tensorVector_cons _ _ w a z.1 z.2
  rw [hw]
  exact (symmetricLaws.powerPrefix sectors twistLaws i).leading.kernel_dualizeFirstOutput
    (symmetricLaws.sectorHSProjector_inner sectors i) sectors T T'
    n m o resolution' f g _ (symmetricLaws.mixedPowers_evaluates sectors twistLaws i T n m _) a b w


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
