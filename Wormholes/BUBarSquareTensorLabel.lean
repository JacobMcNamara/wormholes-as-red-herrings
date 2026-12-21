module

public import Wormholes.BUBarDoubleSquare

/-!
# Double conjugation and disjoint union

Compare the identification of A ⊔ B with its double conjugate
with the one obtained from the identifications for A and B and
the tensorator for conjugation. We test equality of the induced
morphisms in 𝒞_BU^vN by their action on cylinder kets.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B)) (kets.bar (disjointUnion.obj A B)))

/-- First identify A and B with their double conjugates, then apply the tensorator at Ā, B̄. -/
def doubleTensorPost (A B : Obj) :
    boundaryOps.Iso (disjointUnion.obj A B) (kets.bar (disjointUnion.obj (kets.bar A) (kets.bar B))) :=
  boundaryOps.comp (μ (kets.bar A) (kets.bar B)) (boundaryOps.pair (boundaryOps.double A) (boundaryOps.double B))

/-- Compatibility of double conjugation with the tensorator in 𝒞_BU^vN. -/
def DoubleTensorCompatible : Prop :=
  ∀ A B, symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds
    (doubleTensorPost μ A B) ≫
      (barVnFunctor symmetricLaws unitorLaws partitionFunction traceFolds).map
        (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (μ A B)) =
    symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (boundaryOps.double
      (disjointUnion.obj A B))

/-- It suffices to test the two routes on positive cylinders at their common source. -/
theorem doubleTensorCompatible_iff_cylinders :
    DoubleTensorCompatible symmetricLaws unitorLaws partitionFunction traceFolds μ ↔ ∀ A B t, 0 < t →
      (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (A := disjointUnion.obj (kets.bar A)
        (kets.bar B)) (B := kets.bar (disjointUnion.obj A B))
        (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds (μ A B))).val
          (disjointUnion.obj A B)
        (bordisms.ket partitionFunction (boundaryOps.post (doubleTensorPost μ A B)
          (cylinders.cyl (disjointUnion.obj A B) t))) =
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.double (disjointUnion.obj A B))
        (cylinders.cyl (disjointUnion.obj A B) t)) := by
  constructor
  · intro h A B t _
    rw [← symmetricLaws.ketBoundaryIsos.postUnitary_ket, ← symmetricLaws.ketBoundaryIsos.postUnitary_ket]
    exact congrArg (fun f : (⟨disjointUnion.obj A B⟩ : CBUvN bordisms partitionFunction traceFolds) ⟶
      ⟨kets.bar (kets.bar (disjointUnion.obj A B))⟩ => f.val (disjointUnion.obj A B)
        (bordisms.ket partitionFunction (cylinders.cyl (disjointUnion.obj A B) t))) (h A B)
  · intro h A B
    apply Subtype.ext
    apply inBicommutant_ext_cyl partitionFunction traceFolds cylinders _ _
    · intro t ht
      have h' := h A B t ht
      rw [← symmetricLaws.ketBoundaryIsos.postUnitary_ket, ← symmetricLaws.ketBoundaryIsos.postUnitary_ket] at h'
      exact h'
    · exact Subtype.property _
    · exact Subtype.property _

/-- Write the comparison on a cylinder by changing its boundary identifications before applying conjugation. -/
theorem conjugatePost_cylinder_iff {A X : Obj} (e : boundaryOps.Iso A (kets.bar X)) (d : boundaryOps.Iso X
    (kets.bar A))
    {t : ℝ} (ht : 0 < t) :
    (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (A := A) (B := kets.bar X)
      (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds e)).val X
      (bordisms.ket partitionFunction (boundaryOps.post d (cylinders.cyl X t))) =
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.double X) (cylinders.cyl X t)) ↔
    bordisms.ket partitionFunction (boundaryOps.pre (boundaryOps.double X)
      (boundaryOps.post d (cylinders.cyl X t))) =
      bordisms.ket partitionFunction (symmetricLaws.glue.conj ((symmetricLaws.ketBoundaryIsos.postEquiv e).symm
        (cylinders.cyl (kets.bar X) t))) := by
  let c := (symmetricLaws.ketBoundaryIsos.postEquiv e).symm (cylinders.cyl (kets.bar X) t)
  have he : boundaryOps.post e c = cylinders.cyl (kets.bar X) t :=
    (symmetricLaws.ketBoundaryIsos.postEquiv e).apply_symm_apply _
  let T := (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (A := A) (B := kets.bar X)
    (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds e)).val X
  have hi : Function.Injective T := by
    intro x y h
    unfold T at h
    rw [conjugateVn_aux, antiTransport_apply, antiTransport_apply] at h
    exact (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A).symm.injective
      ((symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar X) e).injective
        ((auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X (kets.bar X)).injective
          h))
  have hz : T (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A
    (bordisms.ket partitionFunction c)) =
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.double X) (cylinders.cyl X t)) := by
    unfold T
    rw [conjugateVn_aux, antiTransport_map, symmetricLaws.ketBoundaryIsos.postArrow_val,
      symmetricLaws.ketBoundaryIsos.postFamily_apply,
      symmetricLaws.ketBoundaryIsos.postUnitary_ket, he, ← symmetricLaws.glue.cylinder _ _
        ht, ← hsConjugation_ket symmetricLaws unitorLaws partitionFunction traceFolds,
      auxiliaryConjugation_overlap, symmetricLaws.ketBoundaryIsos.postUnitary_ket]
  change T _ = _ ↔ _ = bordisms.ket partitionFunction (symmetricLaws.glue.conj c)
  rw [← hz, hi.eq_iff, auxiliaryConjugation, LinearIsometryEquiv.trans_apply,
    hsConjugation_ket, ← preUnitary_ket symmetricLaws.ketBoundaryIsos]
  constructor
  · intro h
    apply (relabelSource symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.double X)
      (kets.bar A)).injective
    rw [relabelSource_preUnitary, h]
  · intro h
    rw [← h, relabelSource_preUnitary]

/-- The criterion in terms of cylinder kets with the indicated boundary identifications. -/
theorem doubleTensorCompatible_iff_kets :
    DoubleTensorCompatible symmetricLaws unitorLaws partitionFunction traceFolds μ ↔ ∀ A B t, 0 < t →
      bordisms.ket partitionFunction (boundaryOps.pre (boundaryOps.double (disjointUnion.obj A B))
        (boundaryOps.post (doubleTensorPost μ A B) (cylinders.cyl (disjointUnion.obj A B) t))) =
      bordisms.ket partitionFunction (symmetricLaws.glue.conj ((symmetricLaws.ketBoundaryIsos.postEquiv
        (μ A B)).symm
        (cylinders.cyl (kets.bar (disjointUnion.obj A B)) t))) := by
  rw [doubleTensorCompatible_iff_cylinders]
  exact forall_congr' fun A => forall_congr' fun B => forall_congr' fun _ =>
    forall_congr' fun ht => conjugatePost_cylinder_iff symmetricLaws unitorLaws partitionFunction traceFolds
      (μ A B) (doubleTensorPost μ A B) ht

end Wormholes.TracePairingData.CBU
