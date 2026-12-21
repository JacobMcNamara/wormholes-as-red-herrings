module

public import Wormholes.BUKetComparison
public import Wormholes.BUKetTensor

/-!
# The ket of a disjoint union of bordisms

For f : A ⟶ B and g : C ⟶ V, take the disjoint union of their ket
bordisms and identify the outgoing components as in (3.31).
The left and right unit isomorphisms ∅ ⊔ ∅ ⟶ ∅ agree since the
source is empty. Composition with the empty bordism thus gives
the ket of f ⊔ g. The equality extends by density.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

set_option maxHeartbeats 62000
set_option synthInstance.maxHeartbeats 80000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) {boundaryGeometry : boundaryOps.BoundaryGeometry}
  {conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)}
  (h : boundaryGeometry.ConjugationLaws conj) (b : h.KetLaws)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) {A B C V : Obj}

include b

theorem ketTensor_ket (f : bordisms.Hom A B) (g : bordisms.Hom C V) :
    symmetricLaws.ketTensor h.conjugateTensorAfterSwap partitionFunction traceFolds (bordisms.ket
      partitionFunction f) (bordisms.ket partitionFunction g) =
      bordisms.ket partitionFunction (kets.ketBordism _ _ (disjointUnion.pair f g)) := by
  have he : boundaryOps.unitR spatial.empty = boundaryOps.unitL spatial.empty :=
    boundaryGeometry.carrier.ext (fun x => (boundaryGeometry.carrier.empty.false x).elim)
  rw [ketTensor, ← h.ketTensorIso_eq_nest, kets.ketHomUnitary_ket, kets.ketHomUnitary_ket,
    disjointUnion.tensor_ket,
    he, SpatialData.emptyKet, symmetricLaws.ketBoundaryIsos.postUnitary_ket, compose_ket,
      symmetricLaws.ketBoundaryIsos.postUnitary_ket,
    ← boundaryGeometry.action.post_comp, ← b.pair, boundaryGeometry.action.comp_relabel, spatial.unit_out]

open ContinuousLinearMap in
theorem ketTensor_eq_ketHomUnitary (x : bordisms.HSHom partitionFunction A B)
    (y : bordisms.HSHom partitionFunction C V) :
    symmetricLaws.ketTensor h.conjugateTensorAfterSwap partitionFunction traceFolds x y =
      kets.ketHomUnitary partitionFunction _ _ (disjointUnion.tensor partitionFunction _ _ _ _ x y) := by
  unfold ketTensor
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul z x hx => simp only [map_smul, smul_apply, hx]
  | hket f =>
    induction y using (bordisms.homKernel partitionFunction C V).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul z x hx => simp only [map_smul, smul_apply, hx]
    | hket g =>
      change symmetricLaws.ketTensor h.conjugateTensorAfterSwap partitionFunction traceFolds (bordisms.ket
        partitionFunction f) (bordisms.ket partitionFunction g) =
        kets.ketHomUnitary partitionFunction _ _ (disjointUnion.tensor partitionFunction _ _ _ _
          (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g))
      rw [symmetricLaws.ketTensor_ket h b, disjointUnion.tensor_ket, kets.ketHomUnitary_ket]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
