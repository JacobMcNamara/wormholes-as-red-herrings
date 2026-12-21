module

public import Wormholes.GenUnitPost
public import Wormholes.FiberPure
public import Wormholes.SectorDecompositionSum
public import Wormholes.FiberAtEmpty
public import Wormholes.FiberInduction
public import Wormholes.TensoratorAtUnit

/-!
# The unit laws on the extended Hilbert spaces

In (9.10) tensoring a basis vector with 1 ∈ ℋ̃_∅ preserves its μ-sector.
The unit equations for the tensorator give the original vector in
that summand. The result extends by continuity.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws)
  (hT : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws) {i : sectors.Index}
    {X : ProjectorImage bordisms partitionFunction traceFolds}

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

private theorem unit_gen_expansion {j : sectors.Index} {Y : ProjectorImage bordisms partitionFunction traceFolds}
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (f : sectors.rep i ⟶ X)
      (g : sectors.rep j ⟶ Y)
    (m : sectors.Index) (hm : ∀ p : symmetricLaws.FusionBasisIndex sectors i j,
      symmetricLaws.outputSector sectors i j p = m) :
    symmetricLaws.tensoratorOnBasis sectors tensorators a b f g =
      ∑ z : FiberIndex cylinders sectors m, sectors.basisTensor cylinders z (symmetricLaws.tensoratorComponent
        sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap f g) := by
  unfold tensoratorOnBasis
  rw [Fintype.sum_sigma]
  have h := (symmetricLaws.fusionDecomposition sectors i j).sum_by_label (symmetricLaws.tensorMap f g)
    (sectors.d cylinders)
    (fun p r => (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators)
    (fun k z => sectors.basisTensorLinear cylinders (i := k) (X := symmetricLaws.prod X Y) z) {m}
    (fun p => Finset.mem_singleton.mpr (hm p))
  rw [Finset.sum_singleton] at h
  exact h.symm

include hT

theorem tensoratorOnBasis_unitL (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.unitL X.obj)
      (sectors.basisTensor cylinders a f) =
      symmetricLaws.tensoratorOnBasis sectors tensorators (unitBasis cylinders sectors spatial) a
        (sectors.unitIso spatial).hom f := by
  have he := symmetricLaws.unit_gen_expansion sectors tensorators (unitBasis cylinders sectors spatial) a
    (sectors.unitIso spatial).hom f i (symmetricLaws.unitL_label sectors unitorLaws i)
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at he
  · rw [symmetricLaws.tensoratorComponent_unitL sectors tensorators unitorLaws twistLaws hT] at he
    simp only [dite_true, ite_true, eqToHom_refl, Category.id_comp] at he
    rw [symmetricLaws.post_unitL_basisTensor sectors unitorLaws]
    exact he.symm
  · intro z _ hza
    have hv : z.val ≠ a.val := fun e => hza (Fin.ext e)
    rw [symmetricLaws.tensoratorComponent_unitL sectors tensorators unitorLaws twistLaws hT]
    simp only [dite_true, ite_eq_right hv, Limits.zero_comp, sectors.basisTensor_zero]

theorem tensoratorOnBasis_unitR (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.unitR X.obj)
      (sectors.basisTensor cylinders a f) =
      symmetricLaws.tensoratorOnBasis sectors tensorators a (unitBasis cylinders sectors spatial) f
        (sectors.unitIso spatial).hom := by
  have he := symmetricLaws.unit_gen_expansion sectors tensorators a (unitBasis cylinders sectors spatial) f
    (sectors.unitIso spatial).hom i (symmetricLaws.unitR_label sectors unitorLaws i)
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)] at he
  · rw [symmetricLaws.tensoratorComponent_unitR sectors tensorators unitorLaws twistLaws hT] at he
    simp only [dite_true, ite_true, eqToHom_refl, Category.id_comp] at he
    rw [symmetricLaws.post_unitR_basisTensor sectors unitorLaws]
    exact he.symm
  · intro z _ hza
    have hv : z.val ≠ a.val := fun e => hza (Fin.ext e)
    rw [symmetricLaws.tensoratorComponent_unitR sectors tensorators unitorLaws twistLaws hT]
    simp only [dite_true, ite_eq_right hv, Limits.zero_comp, sectors.basisTensor_zero]

theorem fiberPure_unitL (A : Obj) (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.unitL A) x =
      symmetricLaws.fiberPure sectors tensorators spatial.empty A (sectors.emptyBasisTensor cylinders spatial)
        x := by
  induction x using sectors.fiber_induction cylinders with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]
  | hbasic d =>
    exact (symmetricLaws.tensoratorOnBasis_unitL sectors tensorators unitorLaws twistLaws hT d.2.1 d.2.2).trans
      (symmetricLaws.fiberPure_basic sectors tensorators spatial.empty A ⟨sectors.unitIndex spatial,
        unitBasis cylinders sectors spatial, (sectors.unitIso spatial).hom⟩ d).symm

theorem fiberPure_unitR (A : Obj) (x : sectors.extendedHilbert cylinders A) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.unitR A) x =
      symmetricLaws.fiberPure sectors tensorators A spatial.empty x (sectors.emptyBasisTensor cylinders
        spatial) := by
  induction x using sectors.fiber_induction cylinders with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp only [map_zero, zero_apply]
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul c x hx => simp only [map_smul, smul_apply, hx]
  | hbasic d =>
    exact (symmetricLaws.tensoratorOnBasis_unitR sectors tensorators unitorLaws twistLaws hT d.2.1 d.2.2).trans
      (symmetricLaws.fiberPure_basic sectors tensorators A spatial.empty d ⟨sectors.unitIndex spatial,
        unitBasis cylinders sectors spatial, (sectors.unitIso spatial).hom⟩).symm

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
