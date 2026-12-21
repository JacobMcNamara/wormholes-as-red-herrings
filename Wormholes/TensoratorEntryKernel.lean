module

public import Wormholes.RealTest
public import Wormholes.TensoratorCoordinates

/-!
# Reading slot test vectors against individual states

Individual state readings detect the radical of the real pairing. Entry
and adjoint test vectors are read by four scaled state operations.
-/

@[expose] public noncomputable section
open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
    (symmetricLaws.sectorsInEquations sectors s))

open ComplexCoordinates MorphismDiagrams

/-- The complex signal obtained by pairing with one sample state. -/
def readAt (q : insertions.IndexAtBase) :
    ((insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)) →ₗ[ℝ] ℂ :=
  signal insertions.form (Finsupp.single q 1)

/-- Vanishing of every individual state reading detects zero squared size. -/
theorem squared_eq_zero_iff (z : (insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)) :
    insertions.squared z = 0 ↔ ∀ q, insertions.readAt q z = 0 := by
  rw [← insertions.bothIn_iff]
  constructor
  · intro hz q
    apply (signal_eq_zero_iff insertions.form (Finsupp.single q 1) z).mpr
    exact ⟨by rw [LinearMap.mem_ker.mp hz.1]; rfl,
      by rw [LinearMap.mem_ker.mp hz.2]; rfl⟩
  · intro hz
    have hsing (q : insertions.IndexAtBase) :
        insertions.form z.1 (Finsupp.single q 1) = 0 ∧ insertions.form z.2 (Finsupp.single q 1) = 0 :=
      (signal_eq_zero_iff insertions.form (Finsupp.single q 1) z).mp (hz q)
    have hr (v : insertions.IndexAtBase →₀ ℝ) (hv : ∀ q, insertions.form v (Finsupp.single q 1) = 0) :
        v ∈ LinearMap.ker insertions.form := by
      change insertions.form v = 0
      apply LinearMap.ext
      intro p
      change insertions.form v p = 0
      induction p using Finsupp.induction_linear with
      | zero => exact map_zero _
      | add p q hp hq => rw [map_add, hp, hq, add_zero]
      | single q c =>
        rw [show Finsupp.single q c = c • Finsupp.single q 1 by simp,
          map_smul, hv q, smul_zero]
    exact ⟨hr z.1 (fun q => (hsing q).1), hr z.2 (fun q => (hsing q).2)⟩

/-- A constant vector reads the symmetrized intrinsic state kernel. -/
theorem readAt_constant (p q : insertions.IndexAtBase) (c : ℂ) :
    insertions.readAt q (constantVec (Finsupp.single p 1) c) =
      c * ((insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
        insertions.resolution p q +
        insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
          insertions.resolution q p) / 2) := by
  rw [readAt, signal_constant]
  change c * (insertions.matrix.statePairing insertions.test (Finsupp.single p 1)
    (Finsupp.single q 1) : ℂ) = _
  rw [MatrixDiagrams.statePairing_single, insertions.diagrams.testOf_kernel]
  have hs := insertions.diagrams.kernelOfHom_star cylinders (symmetricLaws.integralSectorDimensions sectors)
    insertions.resolution
    (insertions.hsProjector insertions.empty) p q
  rw [← hs]
  congr 1
  apply Complex.ext <;> simp

/-- The real coordinate sends one sample to the two half-scaled states. -/
theorem op_single_real (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s)
    (q : insertions.IndexAtBase) :
    insertions.op unitorLaws (entryIndex,false) (Finsupp.single q 1) =
      Finsupp.single (((insertions.entryAdjoints unitorLaws entryIndex he).forward q).scale (1/2)) 1 +
        Finsupp.single (((insertions.entryAdjoints unitorLaws entryIndex he).backward q).scale (1/2)) 1 := by
  simp [op, he, AdjointPair.coordinate, AdjointPair.act, AdjointPair.scale,
    MatrixDiagrams.stateOp_single]

/-- The imaginary coordinate uses opposite imaginary half-scalars. -/
theorem op_single_imag (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s)
    (q : insertions.IndexAtBase) :
    insertions.op unitorLaws (entryIndex,true) (Finsupp.single q 1) =
      Finsupp.single (((insertions.entryAdjoints unitorLaws entryIndex he).forward q).scale (-Complex.I/2)) 1 +
        Finsupp.single (((insertions.entryAdjoints unitorLaws entryIndex he).backward q).scale
          (Complex.I/2)) 1 := by
  simp [op, he, AdjointPair.coordinate, AdjointPair.act, AdjointPair.scale,
    MatrixDiagrams.stateOp_single]

/-- Reading multiplication by one entry requires four scaled state readings. -/
theorem readAt_entry (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s)
    (q : insertions.IndexAtBase) (z : (insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)) :
    insertions.readAt q (timesEntry (insertions.op unitorLaws) z entryIndex) =
      insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).forward q).scale (1/2)) z +
        insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).backward q).scale (1/2)) z +
      Complex.I *
        (insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).forward q).scale
          (-Complex.I/2)) z +
          insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).backward q).scale
            (Complex.I/2)) z) := by
  change signal insertions.form (Finsupp.single q 1) (timesEntry (insertions.op unitorLaws) z entryIndex) = _
  rw [signal_entry insertions.form _ (insertions.op unitorLaws) (insertions.op_symmetric unitorLaws),
    insertions.op_single_real unitorLaws entryIndex he q, insertions.op_single_imag unitorLaws entryIndex he q,
    signal_target_add, signal_target_add]
  rfl

/-- Reading an adjoint entry has the same four terms with the imaginary
coordinate subtracted. -/
theorem readAt_adjoint (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s)
    (p q : insertions.IndexAtBase) :
    insertions.readAt q (adjointVec (insertions.op unitorLaws) (Finsupp.single p 1) entryIndex) =
      insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).forward q).scale (1/2))
        (Finsupp.single p 1,0) +
        insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).backward q).scale (1/2))
          (Finsupp.single p 1,0) -
      Complex.I *
        (insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).forward q).scale (-Complex.I/2))
            (Finsupp.single p 1,0) +
          insertions.readAt (((insertions.entryAdjoints unitorLaws entryIndex he).backward q).scale
            (Complex.I/2))
            (Finsupp.single p 1,0)) := by
  change signal insertions.form (Finsupp.single q 1)
    (adjointVec (insertions.op unitorLaws) (Finsupp.single p 1) entryIndex) = _
  rw [signal_adjoint insertions.form _ (insertions.op unitorLaws) (insertions.op_symmetric unitorLaws),
    insertions.op_single_real unitorLaws entryIndex he q, insertions.op_single_imag unitorLaws entryIndex he q,
    signal_target_add, signal_target_add]
  rfl

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
