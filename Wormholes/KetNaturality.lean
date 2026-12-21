module

public import Wormholes.BoundaryMultiplier

/-!
# Naturality of structural boundary maps on completed arrows

The proofs extend the geometric squares one coordinate at a time.
A general incoming arrow remains on the right of each square, so the
equalities hold on entangled inputs as well as disjoint unions.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

namespace KetBoundaryIsos
variable {ketBoundaryIsos : boundaryOps.KetBoundaryIsos} {gluing : boundaryOps.Gluing}
  (co : ketBoundaryIsos.Coherent gluing)
    {E M N X : Obj}

include co in
theorem swap_compose (a : bordisms.HSHom partitionFunction A B) (b : bordisms.HSHom partitionFunction C E)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) :
    ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.swap B E)
      (compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ a b) x) =
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ b a)
      (ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.swap A C) x) := by
  induction a using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
  | hsmul r y hy => simp only [map_smul, smul_apply, hy]
  | hket f =>
    induction b using (bordisms.homKernel partitionFunction C E).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
    | hsmul r y hy => simp only [map_smul, smul_apply, hy]
    | hket g =>
      induction x using (bordisms.homKernel partitionFunction X (disjointUnion.obj A C)).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd y z hy hz => simp only [map_add, hy, hz]
      | hsmul r y hy => simp only [map_smul, hy]
      | hket w =>
        rw [disjointUnion.tensor_ket, disjointUnion.tensor_ket, compose_ket, ketBoundaryIsos.postUnitary_ket,
          ketBoundaryIsos.postUnitary_ket, compose_ket, co.swap]

include co in
theorem assoc_compose (a : bordisms.HSHom partitionFunction A B) (b : bordisms.HSHom partitionFunction C E)
    (c : bordisms.HSHom partitionFunction M N)
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj (disjointUnion.obj A C) M)) :
    ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.assoc B E N)
      (compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _
        (disjointUnion.tensor partitionFunction _ _ _ _ a b) c) x) =
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ a
      (disjointUnion.tensor partitionFunction _ _ _ _ b c))
      (ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.assoc A C M) x) := by
  induction a using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
  | hsmul r y hy => simp only [map_smul, smul_apply, hy]
  | hket f =>
    induction b using (bordisms.homKernel partitionFunction C E).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
    | hsmul r y hy => simp only [map_smul, smul_apply, hy]
    | hket g =>
      induction c using (bordisms.homKernel partitionFunction M N).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
      | hsmul r y hy => simp only [map_smul, smul_apply, hy]
      | hket k =>
        induction x using (bordisms.homKernel partitionFunction X (disjointUnion.obj (disjointUnion.obj A
          C) M)).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd y z hy hz => simp only [map_add, hy, hz]
        | hsmul r y hy => simp only [map_smul, hy]
        | hket w =>
          rw [disjointUnion.tensor_ket, disjointUnion.tensor_ket, disjointUnion.tensor_ket,
            disjointUnion.tensor_ket, compose_ket,
            ketBoundaryIsos.postUnitary_ket, ketBoundaryIsos.postUnitary_ket, compose_ket, co.assoc]

end KetBoundaryIsos

/-- Geometric unitors are natural on every incoming bordism. -/
structure UnitorLaws (boundaryOps : BoundaryOps kets) : Prop where
  left : ∀ {A B X} (f : bordisms.Hom A B) (x : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.unitL B) (bordisms.comp f x) =
      bordisms.comp (disjointUnion.pair (spatial.closed.symm 1) f) (boundaryOps.post (boundaryOps.unitL A) x)
  right : ∀ {A B X} (f : bordisms.Hom A B) (x : bordisms.Hom X A),
    boundaryOps.post (boundaryOps.unitR B) (bordisms.comp f x) =
      bordisms.comp (disjointUnion.pair f (spatial.closed.symm 1)) (boundaryOps.post (boundaryOps.unitR A) x)

namespace KetBoundaryIsos
variable (unitorLaws : boundaryOps.UnitorLaws) {X : Obj}
include unitorLaws

theorem unitL_compose (a : bordisms.HSHom partitionFunction A B) (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitL B)
      (compose partitionFunction traceFolds _ _ _ a x) =
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _
      (spatial.emptyKet partitionFunction) a)
      (ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitL A) x) := by
  induction a using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
  | hsmul r y hy => simp only [map_smul, smul_apply, hy]
  | hket f =>
    induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hsmul r y hy => simp only [map_smul, hy]
    | hket w =>
      unfold SpatialData.emptyKet
      rw [disjointUnion.tensor_ket, compose_ket, ketBoundaryIsos.postUnitary_ket,
        ketBoundaryIsos.postUnitary_ket, compose_ket, unitorLaws.left]

theorem unitR_compose (a : bordisms.HSHom partitionFunction A B) (x : bordisms.HSHom partitionFunction X A) :
    ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitR B)
      (compose partitionFunction traceFolds _ _ _ a x) =
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ a
      (spatial.emptyKet partitionFunction))
      (ketBoundaryIsos.postUnitary partitionFunction X (boundaryOps.unitR A) x) := by
  induction a using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd y z hy hz => simp only [map_add, add_apply, hy, hz]
  | hsmul r y hy => simp only [map_smul, smul_apply, hy]
  | hket f =>
    induction x using (bordisms.homKernel partitionFunction X A).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd y z hy hz => simp only [map_add, hy, hz]
    | hsmul r y hy => simp only [map_smul, hy]
    | hket w =>
      unfold SpatialData.emptyKet
      rw [disjointUnion.tensor_ket, compose_ket, ketBoundaryIsos.postUnitary_ket,
        ketBoundaryIsos.postUnitary_ket, compose_ket, unitorLaws.right]

end KetBoundaryIsos
end BoundaryOps
end Wormholes.TracePairingData
