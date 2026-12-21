module

public import Wormholes.TensoratorEntryKernel
public import Wormholes.PairCommute

/-!
# Evaluating a monomial by two unscaled states
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

open ComplexCoordinates

abbrev overlap (p q : insertions.IndexAtBase) : ℂ :=
  insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
    insertions.resolution p q

/-- For use in finite sums. Unselected entries are only used with a
zero coefficient, and are assigned the identity pair. -/
def pairAt (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex sectors) :
    insertions.EndPair :=
  if h : entryIndex.sectorPair ∈ s then insertions.entryAdjoints unitorLaws entryIndex h
  else { forward := id, backward := id, adjoint := fun _ _ _ => rfl }

theorem pairAt_active (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s) :
    insertions.pairAt unitorLaws entryIndex = insertions.entryAdjoints unitorLaws entryIndex
      he := by rw [pairAt, dite_eq_left he]

def Reading (z : (insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)) (c : ℂ)
    (p r : insertions.IndexAtBase) : Prop :=
  ∀ q, insertions.readAt q z = c * ((insertions.overlap p q + insertions.overlap q r) / 2)

theorem reading_constant (p : insertions.IndexAtBase) (c : ℂ) :
    insertions.Reading (constantVec (Finsupp.single p 1) c) c p p :=
  fun q => insertions.readAt_constant p q c

private theorem plus_axis (c a b d f : ℂ) :
    c * ((1/2*a + 1/2*b)/2) + c * ((1/2*d + 1/2*f)/2) +
      Complex.I * (c * ((Complex.I/2*a + -Complex.I/2*b)/2) +
        c * ((-Complex.I/2*d + Complex.I/2*f)/2)) =
    c * ((d+b)/2) := by
  linear_combination (c*(a-b-d+f)/4) * Complex.I_sq

theorem reading_entry (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s)
    {z : (insertions.IndexAtBase →₀ ℝ) × (insertions.IndexAtBase →₀ ℝ)} {c : ℂ} {p r : insertions.IndexAtBase}
    (h : insertions.Reading z c p r) :
    insertions.Reading (timesEntry (insertions.op unitorLaws) z entryIndex) c ((insertions.pairAt unitorLaws
      entryIndex).forward p)
      ((insertions.pairAt unitorLaws entryIndex).backward r) := by
  intro q
  rw [insertions.readAt_entry unitorLaws entryIndex he, h, h, h, h, insertions.pairAt_active unitorLaws
    entryIndex he]
  unfold overlap
  rw [(insertions.entryAdjoints unitorLaws entryIndex he).adjoint insertions.resolution p q,
    ← (insertions.entryAdjoints unitorLaws entryIndex he).adjoint insertions.resolution q r]
  simp only [kernelOfHom_scale_left, kernelOfHom_scale_right, star_div₀, star_one,
    star_neg, Complex.star_def, map_ofNat, Complex.conj_I, neg_neg]
  exact plus_axis _ _ _ _ _


private theorem minus_axis (a b d f : ℂ) :
    ((1/2*a + 1/2*b)/2) + ((1/2*d + 1/2*f)/2) -
      Complex.I * (((Complex.I/2*a + -Complex.I/2*b)/2) +
        ((-Complex.I/2*d + Complex.I/2*f)/2)) =
    ((a+f)/2) := by
  linear_combination (-(a-b-d+f)/4) * Complex.I_sq

theorem reading_adjoint (unitorLaws : boundaryOps.UnitorLaws) (entryIndex :
    symmetricLaws.TensoratorEntryIndex sectors) (he : entryIndex.sectorPair ∈ s)
    (p : insertions.IndexAtBase) :
    insertions.Reading (adjointVec (insertions.op unitorLaws) (Finsupp.single p 1) entryIndex) 1
      ((insertions.pairAt unitorLaws entryIndex).backward p)
      ((insertions.pairAt unitorLaws entryIndex).forward p) := by
  intro q
  have h (r : insertions.IndexAtBase) : insertions.readAt r (Finsupp.single p 1,0) =
      (insertions.overlap p r + insertions.overlap r p)/2 := by
    simpa only [constantVec, Complex.one_re, Complex.one_im, one_smul, zero_smul, one_mul]
      using insertions.readAt_constant p r 1
  rw [insertions.readAt_adjoint unitorLaws entryIndex he, h, h, h, h, insertions.pairAt_active unitorLaws
    entryIndex he, one_mul]
  unfold overlap
  have had (x y : insertions.IndexAtBase) :
      insertions.overlap ((insertions.entryAdjoints unitorLaws entryIndex he).backward x) y =
        insertions.overlap x ((insertions.entryAdjoints unitorLaws entryIndex he).forward y) :=
    (insertions.entryAdjoints unitorLaws entryIndex he).act_adjoint insertions.resolution
      (insertions.resolution insertions.empty) true x y
  unfold overlap at had
  rw [had p q, ← had q p]
  simp only [kernelOfHom_scale_left, kernelOfHom_scale_right, star_div₀, star_one,
    star_neg, Complex.star_def, map_ofNat, Complex.conj_I, neg_neg]
  exact minus_axis _ _ _ _

end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
