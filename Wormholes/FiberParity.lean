module

public import Wormholes.FiberPost
public import Wormholes.FiberEuclideanEvolution
public import Wormholes.Grading
public import Wormholes.FusionParity

/-!
# Parity of the sector Hilbert spaces

The geometric twist acts by the intrinsic sign on every copy of a simple
column. This makes every regular multiplier even, including the bordism maps.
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
  (twistLaws : boundaryOps.TwistLaws) {A B : Obj} {i : sectors.Index}
    {X : ProjectorImage bordisms partitionFunction traceFolds}

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

theorem fiberTwist_coord (x : sectors.extendedHilbert cylinders A) (d : sectors.SectorFiberIndex cylinders) :
    sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.twist A) x d =
      symmetricLaws.sign twistLaws sectors d.1 • x d := by
  let w := repHSProjector cylinders sectors d.1
  have hc : compose partitionFunction traceFolds _ _ A (x d).val w.ket = (x d).val :=
    projSpace_fixed _ (x d)
  have hs : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction _ (boundaryOps.twist _) w.ket =
    symmetricLaws.sign twistLaws sectors d.1 • w.ket :=
    symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.swaps.invol twistLaws.natural
      _ (sectors.minimal d.1) _ w.eq
  have hn := symmetricLaws.ketBoundaryIsos.postUnitary_twist_natural_compose partitionFunction traceFolds
    twistLaws.natural (x d).val w.ket
  rw [hc, hs, map_smul, hc] at hn
  exact Subtype.ext hn

/-- The geometric twist is the parity operator. -/
def fiberGrade (twistLaws : boundaryOps.TwistLaws) (A : Obj) : Grading (sectors.extendedHilbert cylinders
    A) where
  parity := sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.twist A)
  involutive := by
    intro x
    apply lp.ext
    funext d
    rw [symmetricLaws.fiberTwist_coord sectors twistLaws, symmetricLaws.fiberTwist_coord sectors twistLaws,
      smul_smul, ← sq,
      symmetricLaws.sign_sq twistLaws sectors, one_smul]

theorem fiberGrade_coord (x : sectors.extendedHilbert cylinders A) (d : sectors.SectorFiberIndex cylinders) :
    (symmetricLaws.fiberGrade sectors twistLaws A).parity x d = symmetricLaws.sign twistLaws sectors d.1 • x d :=
  symmetricLaws.fiberTwist_coord sectors twistLaws x d

theorem fiberGrade_basisTensor (a : FiberIndex cylinders sectors i) (f : sectors.rep i ⟶ X) :
    (symmetricLaws.fiberGrade sectors twistLaws X.obj).parity (sectors.basisTensor cylinders a f) =
      symmetricLaws.sign twistLaws sectors i • sectors.basisTensor cylinders a f := by
  apply lp.ext
  funext d
  rw [symmetricLaws.fiberGrade_coord, lp.coeFn_smul, Pi.smul_apply]
  by_cases hd : d = ⟨i,a⟩
  · subst d
    rfl
  · rw [SectorRepresentatives.basisTensor, lp.single_apply_ne _ _ _ hd, smul_zero, smul_zero]

theorem fiberGrade_empty :
    (symmetricLaws.fiberGrade sectors twistLaws spatial.empty).parity (sectors.fiberEvolution cylinders
      spatial).one =
      (sectors.fiberEvolution cylinders spatial).one := by
  change sectors.fiberPost cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue (boundaryOps.twist
    spatial.empty) _ = _
  rw [twistLaws.empty]
  exact sectors.fiberPost_ident cylinders symmetricLaws.ketBoundaryIsos symmetricLaws.glue symmetricLaws.posts
    spatial.empty (sectors.fiberEvolution cylinders spatial).one

/-- All multipliers preserve the intrinsic parity of each column. -/
theorem fiberGrade_map (leftFamily : bordisms.LeftFamily partitionFunction A B)
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (x : sectors.extendedHilbert cylinders A) :
    (symmetricLaws.fiberGrade sectors twistLaws B).parity (sectors.fiberMap cylinders leftFamily hT x) =
      sectors.fiberMap cylinders leftFamily hT ((symmetricLaws.fiberGrade sectors twistLaws A).parity x) := by
  apply lp.ext
  funext d
  rw [symmetricLaws.fiberGrade_coord, sectors.fiberMap_apply, sectors.fiberMap_apply,
    symmetricLaws.fiberGrade_coord, map_smul]

theorem fiberGrade_op (f : bordisms.Hom A B) (x : sectors.extendedHilbert cylinders A) :
    (symmetricLaws.fiberGrade sectors twistLaws B).parity (sectors.fiberOp cylinders f x) =
      sectors.fiberOp cylinders f ((symmetricLaws.fiberGrade sectors twistLaws A).parity x) :=
  symmetricLaws.fiberGrade_map sectors twistLaws _ (regularL_inBicommutant partitionFunction traceFolds
    (bordisms.ket partitionFunction f)) x

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
