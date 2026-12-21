module

public import Wormholes.PartialTransposeDagger
public import Wormholes.PowerHeadSwap
public import Wormholes.PowerTensorTest

/-!
# Partial trace of the symmetry for a simple object μ (§9.2)

Exchange two copies of μ and trace over one copy. The result is
θ_μ, hence +1 for a boson and −1 for a fermion. Tensoring with
the identity of a finite-dimensional object Y gives the same sign
times the identity of μ ⊔ Y. No simplicity assumption on Y is used.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)
  {W J : ProjectorImage bordisms partitionFunction traceFolds} (w : W.HSProjector) (j : J.HSProjector)

theorem prodHSProjector_legL :
    symmetricLaws.ketBoundaryIsos.partialComposition.legL partitionFunction V.projector X.obj
      (disjointUnion.obj V.obj X.obj) (symmetricLaws.prodHSProjector v x).ket =
      (symmetricLaws.prodHSProjector v x).ket := by
  let a := symmetricLaws.prodHSProjector v x
  let b := symmetricLaws.ketBoundaryIsos.partialComposition.legR partitionFunction X.projector V.obj
    (disjointUnion.obj V.obj X.obj) a.ket
  have ha : a.ket = symmetricLaws.ketBoundaryIsos.partialComposition.legL partitionFunction V.projector X.obj
    (disjointUnion.obj V.obj X.obj) b :=
    (a.fix cylinders).symm
  change symmetricLaws.ketBoundaryIsos.partialComposition.legL partitionFunction V.projector X.obj
    (disjointUnion.obj V.obj X.obj) a.ket = a.ket
  rw [ha, TensorData.PartialComposition.legL_apply, TensorData.PartialComposition.legL_apply,
    LinearIsometryEquiv.apply_symm_apply, V.isProjector.idem]

theorem leftTrace_headSwap (e : ℂ)
    (he : symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction V.obj (boundaryOps.twist V.obj) v.ket =
      e • v.ket) :
    symmetricLaws.leftTrace (symmetricLaws.prodHSProjector v x) (symmetricLaws.prodHSProjector v x) v
      (symmetricLaws.headSwap v v x).hom =
      e • 𝟙 (symmetricLaws.prod V X) := by
  apply (symmetricLaws.prodHSProjector v x).outKet_inner_ext
  intro f
  have hk := symmetricLaws.outKet_post (Y := symmetricLaws.prod V (symmetricLaws.prod V X))
    (symmetricLaws.prodHSProjector v (symmetricLaws.prodHSProjector v x))
    (boundaryOps.frontSwap V.obj X.obj) (symmetricLaws.headSwap v v x).hom (symmetricLaws.headSwap_front_val v x)
  rw [symmetricLaws.leftTrace_pairing, hk, symmetricLaws.outKet_tensor, v.outKet_id cylinders,
    ProjectorImage.HSProjector.outKet_smul, inner_smul_right,
    (symmetricLaws.prodHSProjector v x).outKet_id cylinders]
  have h := symmetricLaws.ketBoundaryIsos.tensor_swap_inner_projector partitionFunction traceFolds
    (boundaryOps.frontSwap V.obj X.obj)
    (symmetricLaws.dualityAndSymmetry.swap_gram symmetricLaws.glue symmetricLaws.trace symmetricLaws.swaps)
      V.isProjector v.eq e he
    ((symmetricLaws.prodHSProjector v x).outKet f) (symmetricLaws.prodHSProjector v x).ket
  rw [symmetricLaws.prodHSProjector_legL] at h
  exact h

theorem sectorPartialTraceOfSymmetry (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) :
    symmetricLaws.PartialTraceOfSymmetry ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
      (symmetricLaws.sign twistLaws sectors i) := by
  intro Y y
  let a := (sectors.rep i).hsProjector cylinders (sectors.minimal i)
  have hs := symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_apply partitionFunction symmetricLaws.glue
    traceFolds symmetricLaws.swaps.invol twistLaws.natural
    (sectors.rep i) (sectors.minimal i) a.ket a.eq
  have h := symmetricLaws.leftTrace_headSwap y a (symmetricLaws.sign twistLaws sectors i) hs
  rw [symmetricLaws.headSwap_unitary, ← symmetricLaws.leftTrace_dagger, h, imageDagger_smul, imageDagger_id]
  rcases symmetricLaws.sign_cases twistLaws sectors i with h'|h' <;> simp [h']


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
