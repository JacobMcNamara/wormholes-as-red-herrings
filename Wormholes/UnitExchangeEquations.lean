module

public import Wormholes.FusionMatrices
public import Wormholes.MatrixForms

/-!
# The unit and symmetry equations for the tensorator (9.11)

A family φ consists of a unitary matrix φ_{μν} for each ordered
pair of sectors. A column corresponds to eₐ ⊗ e_b. A row corresponds
to a summand p of μ ⊔ ν of type ρ and a basis vector e_z of ℂ^{d_ρ}.
The unknown in each equation is the corresponding matrix entry.

The unit equations compare with the chosen unitors. The symmetry
equation includes the Koszul factor (−1)^{F_μ F_ν}. Coherence also
requires the associativity equation, imposed separately.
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
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Families of unitary matrices of the form (9.11), before imposing coherence. -/
abbrev TensoratorMatrices := sectors.Tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing

abbrev TensoratorEquation := sectors.MatrixEquation cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing

/-- The indices of a matrix entry of (9.11), using partial composition of
bordisms. Evaluation at a tensorator is defined in `TensoratorSpace`. -/
abbrev TensoratorEntryIndex := sectors.TensoratorEntryIndex cylinders
    symmetricLaws.ketBoundaryIsos.partialComposition symmetricLaws.coherent.gluing

/-- An index in the standard basis of 𝒵(μ) = ℂ^{d_μ} in (9.9). -/
abbrev FiberIndex (cylinders : bordisms.CylinderSemigroup) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (i : sectors.Index) := Fin (sectors.d cylinders i)

/-- The index of row (p,z) and column (a,b) of φ^𝒵_{μν}. -/
def entryIndex (i j : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i j)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i j p))
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) :
      symmetricLaws.TensoratorEntryIndex sectors :=
  ⟨(i,j), ⟨p,z⟩, (a,b)⟩

def unitBasis (cylinders : bordisms.CylinderSemigroup) (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (spatial : bordisms.SpatialData) : FiberIndex cylinders sectors
    (sectors.unitIndex spatial) :=
  ⟨0, sectors.d_pos cylinders _⟩

theorem unitBasis_unique (z : FiberIndex cylinders sectors (sectors.unitIndex spatial)) : z =
    unitBasis cylinders sectors spatial := by
  apply Fin.ext
  have h : z.val < 1 := z.isLt.trans_le (sectors.d_unit cylinders spatial).le
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)

variable (unitorLaws : boundaryOps.UnitorLaws)

def unitLEquation (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
    (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex spatial) i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i p))
      (a : FiberIndex cylinders sectors i) : symmetricLaws.TensoratorEquation sectors where
  linear := Finsupp.single (symmetricLaws.entryIndex sectors (sectors.unitIndex spatial) i p z
    (unitBasis cylinders sectors spatial) a) 1
  quadratic := 0
  target := if z.val = a.val then symmetricLaws.unitLMatrix sectors unitorLaws i p () else 0

theorem unitLEquation_iff (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex
    spatial) i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i p))
      (a : FiberIndex cylinders sectors i) (tensorators : symmetricLaws.TensoratorMatrices sectors) :
    (symmetricLaws.unitLEquation sectors unitorLaws i p z a).Holds tensorators ↔
      (symmetricLaws.entryIndex sectors (sectors.unitIndex spatial) i p z (unitBasis cylinders sectors
        spatial) a).eval tensorators =
        if z.val = a.val then symmetricLaws.unitLMatrix sectors unitorLaws i p () else 0 := by
  rw [SectorRepresentatives.MatrixEquation.Holds, SectorRepresentatives.MatrixEquation.value_eq_evaluations]
  simp [unitLEquation, SectorRepresentatives.linearEvaluation]

def unitREquation (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
    (p : symmetricLaws.FusionBasisIndex sectors i (sectors.unitIndex spatial))
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i (sectors.unitIndex spatial) p))
      (a : FiberIndex cylinders sectors i) : symmetricLaws.TensoratorEquation sectors where
  linear := Finsupp.single (symmetricLaws.entryIndex sectors i (sectors.unitIndex spatial) p z a
    (unitBasis cylinders sectors spatial)) 1
  quadratic := 0
  target := if z.val = a.val then symmetricLaws.unitRMatrix sectors unitorLaws i p () else 0

theorem unitREquation_iff (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i
    (sectors.unitIndex spatial))
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i (sectors.unitIndex spatial) p))
      (a : FiberIndex cylinders sectors i) (tensorators : symmetricLaws.TensoratorMatrices sectors) :
    (symmetricLaws.unitREquation sectors unitorLaws i p z a).Holds tensorators ↔
      (symmetricLaws.entryIndex sectors i (sectors.unitIndex spatial) p z a (unitBasis cylinders sectors
        spatial)).eval tensorators =
        if z.val = a.val then symmetricLaws.unitRMatrix sectors unitorLaws i p () else 0 := by
  rw [SectorRepresentatives.MatrixEquation.Holds, SectorRepresentatives.MatrixEquation.value_eq_evaluations]
  simp [unitREquation, SectorRepresentatives.linearEvaluation]

/-- The Koszul sign (−1)^{F_μ F_ν}. -/
def exchangeSign (twistLaws : boundaryOps.TwistLaws) (i j : sectors.Index) : ℂ :=
  if symmetricLaws.sign twistLaws sectors i = -1 ∧ symmetricLaws.sign twistLaws sectors j = -1 then -1 else 1

theorem exchangeSign_sq (twistLaws : boundaryOps.TwistLaws) (i j : sectors.Index) :
    symmetricLaws.exchangeSign sectors twistLaws i j ^ 2 = 1 := by
  unfold exchangeSign
  split <;> norm_num

/-- Extend by zero for out-of-range coordinates. Such terms also have
zero structural matrix entry, by the simple-label selection rule. -/
def swapTerm (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i) (z : ℕ)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j)
      (p : symmetricLaws.FusionBasisIndex sectors i j) : symmetricLaws.TensoratorEntryIndex sectors →₀ ℂ :=
  if hz : z < sectors.d cylinders (symmetricLaws.outputSector sectors i j p) then
    Finsupp.single (symmetricLaws.entryIndex sectors i j p ⟨z,hz⟩ a b) (symmetricLaws.swapMatrix sectors i j q p)
  else 0

def swapEquation (twistLaws : boundaryOps.TwistLaws) (i j : sectors.Index)
    (q : symmetricLaws.FusionBasisIndex sectors j i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j i q))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) :
      symmetricLaws.TensoratorEquation sectors where
  linear := (∑ p, symmetricLaws.swapTerm sectors i j q z.val a b p) -
    Finsupp.single (symmetricLaws.entryIndex sectors j i q z b a) (symmetricLaws.exchangeSign sectors twistLaws
      i j)
  quadratic := 0
  target := 0

theorem swapEquation_iff (twistLaws : boundaryOps.TwistLaws) (i j : sectors.Index)
    (q : symmetricLaws.FusionBasisIndex sectors j i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors j i q))
      (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (tensorators :
      symmetricLaws.TensoratorMatrices sectors) :
    (symmetricLaws.swapEquation sectors twistLaws i j q z a b).Holds tensorators ↔
      (∑ p : symmetricLaws.FusionBasisIndex sectors i j, if hz : z.val < sectors.d cylinders
        (symmetricLaws.outputSector sectors i j p) then
        symmetricLaws.swapMatrix sectors i j q p * (symmetricLaws.entryIndex sectors i j p ⟨z.val,hz⟩ a
          b).eval tensorators else 0) =
      symmetricLaws.exchangeSign sectors twistLaws i j * (symmetricLaws.entryIndex sectors j i q z b a).eval
        tensorators := by
  rw [SectorRepresentatives.MatrixEquation.Holds, SectorRepresentatives.MatrixEquation.value_eq_evaluations]
  simp only [swapEquation, map_zero, add_zero, map_sub, map_sum, sub_eq_zero]
  simp [swapTerm, apply_dite, SectorRepresentatives.linearEvaluation]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
