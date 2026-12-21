module

public import Wormholes.BUHSProjectorCriterion
public import Wormholes.BUCompressedCylinder
public import Wormholes.BUHilbertSchmidt

/-!
# Existence of a limit of cylinder states as t ↓ 0

The cylinder state projected to X has a Hilbert space limit precisely
when 1_X is Hilbert–Schmidt, equivalently when X has finite categorical
dimension. Passing to the ket via the unitary induced by (3.31)
preserves the criterion.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (cylinders : bordisms.CylinderSemigroup)

theorem cylinderKet_exists_iff (A : ProjectorImage bordisms partitionFunction traceFolds) :
    (∃ k, Tendsto (cylinderKet cylinders A) (𝓝[>] 0) (𝓝 k)) ↔
      IsFiniteDimensional cylinders (ofProjector.{w} A) := by
  rw [finite_iff_hsProjector]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨k, (cylinderKet_limit_iff cylinders A k).mp hk⟩⟩
  · rintro ⟨a⟩
    exact ⟨a.ket, cylinderKet_tendsto cylinders a⟩

theorem cylinderKet_exists_iff_hilbertSchmidt (A : ProjectorImage bordisms partitionFunction traceFolds) :
    (∃ k, Tendsto (cylinderKet cylinders A) (𝓝[>] 0) (𝓝 k)) ↔
      IsHilbertSchmidt cylinders (𝟙 (ofProjector.{w} A)) :=
  (cylinderKet_exists_iff cylinders A).trans (hilbertSchmidt_id_iff cylinders _).symm

theorem cylinderKet_identity_exists_iff (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) (V : Obj) :
    (∃ k, Tendsto (fun s => bordisms.ket partitionFunction (cylinders.cyl V s)) (𝓝[>] 0) (𝓝 k)) ↔
      IsFiniteDimensional cylinders (ofProjector.{w} (identityProjector partitionFunction traceFolds V)) := by
  rw [← cylinderKet_exists_iff, funext (cylinderKet_identity cylinders partitionFunction traceFolds V)]
  exact Iff.rfl

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} (kets : KetBordisms spatial disjointUnion cylinders)

theorem cylinderKetLimit_iff (A : ProjectorImage bordisms partitionFunction traceFolds)
    (k : bordisms.HSHom partitionFunction spatial.empty (disjointUnion.obj A.obj (kets.bar A.obj))) :
    Tendsto (fun s => kets.ketHomUnitary partitionFunction A.obj A.obj (cylinderKet cylinders A s)) (𝓝[>] 0)
      (𝓝 k) ↔
      regularL partitionFunction traceFolds ((kets.ketHomUnitary partitionFunction A.obj A.obj).symm k) =
        A.projector := by
  rw [← cylinderKet_limit_iff]
  constructor
  · intro h
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (kets.ketHomUnitary partitionFunction A.obj A.obj).symm.continuous.continuousAt.tendsto.comp h
  · intro h
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
      (kets.ketHomUnitary partitionFunction A.obj A.obj).continuous.continuousAt.tendsto.comp h

theorem cylinderKetMorphism_exists_iff (A : ProjectorImage bordisms partitionFunction traceFolds) :
    (∃ k, Tendsto (fun s => kets.ketHomUnitary partitionFunction A.obj A.obj (cylinderKet cylinders A s))
      (𝓝[>] 0) (𝓝 k)) ↔
      IsFiniteDimensional cylinders (ofProjector.{w} A) := by
  rw [finite_iff_hsProjector]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨_, (cylinderKetLimit_iff kets A k).mp hk⟩⟩
  · rintro ⟨a⟩
    exact ⟨_, (kets.ketHomUnitary partitionFunction A.obj A.obj).continuous.continuousAt.tendsto.comp
      (cylinderKet_tendsto cylinders a)⟩

theorem cylinderKetMorphism_identity_exists_iff (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (V : Obj) :
    (∃ k, Tendsto (fun s => bordisms.ket partitionFunction (kets.ketBordism V V (cylinders.cyl V s))) (𝓝[>] 0)
      (𝓝 k)) ↔
      IsFiniteDimensional cylinders (ofProjector.{w} (identityProjector partitionFunction traceFolds V)) := by
  rw [← cylinderKetMorphism_exists_iff kets]
  simp only [cylinderKet_identity]
  change _ ↔ ∃ k, Tendsto (fun s => kets.ketHomUnitary partitionFunction V V (bordisms.ket partitionFunction
    (cylinders.cyl V s))) (𝓝[>] 0) (𝓝 k)
  simp only [kets.ketHomUnitary_ket]

variable {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)

theorem cylinderKet_exists_iff_rightDual (A : ProjectorImage bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (∃ k, Tendsto (cylinderKet cylinders A) (𝓝[>] 0) (𝓝 k)) ↔
      Nonempty (HasRightDual (ofProjector.{w} A)) :=
  (cylinderKet_exists_iff cylinders A).trans (hasRightDual_iff symmetricLaws boundaryGeometry _).symm

theorem cylinderKetMorphism_exists_iff_rightDual (A : ProjectorImage bordisms partitionFunction traceFolds) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (∃ k, Tendsto (fun s => kets.ketHomUnitary partitionFunction A.obj A.obj (cylinderKet cylinders A s))
      (𝓝[>] 0) (𝓝 k)) ↔
      Nonempty (HasRightDual (ofProjector.{w} A)) :=
  (cylinderKetMorphism_exists_iff kets A).trans (hasRightDual_iff symmetricLaws boundaryGeometry _).symm

theorem cylinderKet_identity_exists_iff_rightDual (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)
    (V : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (∃ k, Tendsto (fun s => bordisms.ket partitionFunction (cylinders.cyl V s)) (𝓝[>] 0) (𝓝 k)) ↔
      Nonempty (HasRightDual (ofProjector.{w} (identityProjector partitionFunction traceFolds V))) :=
  (cylinderKet_identity_exists_iff cylinders partitionFunction traceFolds V).trans (hasRightDual_iff
    symmetricLaws boundaryGeometry _).symm

theorem cylinderKetMorphism_identity_exists_iff_rightDual (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds)
    (V : Obj) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (∃ k, Tendsto (fun s => bordisms.ket partitionFunction (kets.ketBordism V V (cylinders.cyl V s))) (𝓝[>] 0)
      (𝓝 k)) ↔
      Nonempty (HasRightDual (ofProjector.{w} (identityProjector partitionFunction traceFolds V))) :=
  (cylinderKetMorphism_identity_exists_iff kets partitionFunction traceFolds V).trans (hasRightDual_iff
    symmetricLaws boundaryGeometry _).symm

end Wormholes.TracePairingData.CBU
