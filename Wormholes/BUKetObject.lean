module

public import Wormholes.BUCopyBasis
public import Wormholes.BUSectorOperators

/-!
# A ket object for a simple sector and a Hilbert space

Realize a Hilbert coefficient by a sum of copies of the chosen sector, indexed
by an orthonormal basis of the coefficient space.  The inclusions of the copies
recover that space in the specified sector.  Every other multiplicity is zero.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

/-- A basis index in the same universe as the coefficient Hilbert space. -/
def ketIndex (K : HilbertObject.{w}) : Type w := ↥(exists_hilbertBasis ℂ K.space).choose

/-- Fix a Hilbert basis for each coefficient space, independently of the sector. -/
def ketBasis (K : HilbertObject.{w}) : HilbertBasis (ketIndex K) ℂ K.space :=
  (exists_hilbertBasis ℂ K.space).choose_spec.choose

/-- The object with coefficient K in sector i. -/
def ketObj (i : sectors.Index) (K : HilbertObject.{w}) : CBU.{w} bordisms partitionFunction traceFolds :=
  sum (fun _ : ketIndex K => sector sectors i)

/-- The multiplicity in sector i is isometrically identified with K. -/
def ketEquiv (i : sectors.Index) (K : HilbertObject.{w}) :
    K.space ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i (ketObj sectors i K) :=
  copyEquiv (sector_simple.{w} sectors cylinders i) (ketBasis K)

/-- The basis vector labelled k maps to the inclusion of its copy. -/
@[simp] theorem ketEquiv_apply (i : sectors.Index) (K : HilbertObject.{w}) (k : ketIndex K) :
    ketEquiv sectors cylinders i K (ketBasis K k) = ιSum (fun _ : ketIndex K => sector sectors i) k :=
  copyEquiv_apply (sector_simple.{w} sectors cylinders i) (ketBasis K) k

/-- No other sector occurs in this object. -/
theorem ket_other (K : HilbertObject.{w}) {i j : sectors.Index} (h : j ≠ i) :
    Subsingleton (sectorHilbert sectors cylinders j (ketObj sectors i K)) := by
  have hz (u : sector sectors j ⟶ sum (fun _ : ketIndex K => sector sectors i)) : u = 0 := by
    have hd : dagger u = 0 := by
      apply sum_hom_ext (fun _ : ketIndex K => sector sectors i)
      intro k
      rw [Limits.comp_zero]
      exact sector_orthogonal sectors (Ne.symm h) _
    simpa only [dagger_dagger, dagger_zero] using congrArg dagger hd
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

end Wormholes.TracePairingData.CBU
