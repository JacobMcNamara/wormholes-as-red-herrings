module

public import Wormholes.BUKetLift

/-!
# Uniqueness of a Hilbert coefficient object

Fix a simple sector and identify its multiplicity with a given Hilbert
space. For every realization with no other sectors there is a unique
unitary comparison respecting this identification. In particular the
auxiliary choice of Hilbert basis in the ket construction is immaterial.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) (i : sectors.Index) (K : HilbertObject.{w})

section Realization

variable (X : CBU.{w} bordisms partitionFunction traceFolds) (e : K.space ≃ₗᵢ[ℂ] sectorHilbert sectors
  cylinders i X)

theorem ketLift_equiv_apply (x : K.space) :
    sectorMap sectors cylinders i (ketLift sectors cylinders i (K := K) (X := X) e)
      (ketEquiv sectors cylinders i K x) = e x :=
  ketLift_apply sectors cylinders i (K := K) (X := X) e x

theorem dagger_ketLift_equiv_apply (x : K.space) :
    sectorMap sectors cylinders i (dagger (ketLift sectors cylinders i (K := K) (X := X) e)) (e x) =
      ketEquiv sectors cylinders i K x := by
  rw [sectorMap_dagger]
  apply ext_inner_left ℂ
  intro y
  obtain ⟨z, rfl⟩ := (ketEquiv sectors cylinders i K).surjective y
  rw [ContinuousLinearMap.adjoint_inner_right, ketLift_equiv_apply,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

variable (ho : ∀ j, j ≠ i → Subsingleton (sectorHilbert sectors cylinders j X))

/-- The canonical comparison with any other realization of this coefficient. -/
def ketIso : ketObj sectors i K ≅ X where
  hom := ketLift sectors cylinders i e
  inv := dagger (ketLift sectors cylinders i e)
  hom_inv_id := by
    apply ket_ext sectors cylinders i
    intro x
    rw [sectorMap_comp, ContinuousLinearMap.comp_apply, ketLift_equiv_apply,
      dagger_ketLift_equiv_apply, sectorMap_id]
    rfl
  inv_hom_id := by
    apply sectorMap_ext_of_support sectors cylinders i ho
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [sectorMap_comp, ContinuousLinearMap.comp_apply, dagger_ketLift_equiv_apply,
      ketLift_equiv_apply, sectorMap_id]
    rfl

@[simp] theorem ketIso_inv : (ketIso sectors cylinders i K X e ho).inv =
    dagger (ketIso sectors cylinders i K X e ho).hom := rfl

@[simp] theorem ketIso_apply (x : K.space) :
    sectorMap sectors cylinders i (ketIso sectors cylinders i K X e ho).hom (ketEquiv sectors cylinders i K
      x) = e x :=
  ketLift_equiv_apply sectors cylinders i K X e x

include ho in
/-- Uniqueness is over the specified isometric identification of the multiplicity. -/
theorem exists_unique_ket_unitary :
    ∃! u : ketObj sectors i K ≅ X, u.inv = dagger u.hom ∧
      ∀ x : K.space, sectorMap sectors cylinders i u.hom (ketEquiv sectors cylinders i K x) = e x := by
  refine ⟨ketIso sectors cylinders i K X e ho, ⟨rfl, ketIso_apply sectors cylinders i K X e ho⟩, ?_⟩
  intro v hv
  apply Iso.ext
  apply ket_ext sectors cylinders i
  intro x
  exact (hv.2 x).trans (ketIso_apply sectors cylinders i K X e ho x).symm

end Realization

/-- Sums of arbitrary families of copies have no other sectors. -/
theorem copy_other (κ : Type w) {j : sectors.Index} (h : j ≠ i) :
    Subsingleton (sectorHilbert sectors cylinders j (sum (fun _ : κ => sector sectors i))) := by
  have hz (u : sector sectors j ⟶ sum (fun _ : κ => sector sectors i)) : u = 0 := by
    have hd : dagger u = 0 := by
      apply sum_hom_ext (fun _ : κ => sector sectors i)
      intro k
      rw [Limits.comp_zero]
      exact sector_orthogonal sectors h.symm _
    simpa only [dagger_dagger, dagger_zero] using congrArg dagger hd
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

variable {κ : Type w} (b : HilbertBasis κ ℂ K.space)

/-- A unitary from the chosen ket object to the sum formed with any other basis. -/
def ketBasisIso : ketObj sectors i K ≅ sum (fun _ : κ => sector sectors i) :=
  ketIso sectors cylinders i K _ (copyEquiv (sector_simple.{w} sectors cylinders i) b)
    (fun _ h => copy_other sectors cylinders i κ h)

@[simp] theorem ketBasisIso_inv :
    (ketBasisIso sectors cylinders i K b).inv = dagger (ketBasisIso sectors cylinders i K b).hom := rfl

theorem ketBasisIso_apply (x : K.space) :
    sectorMap sectors cylinders i (ketBasisIso sectors cylinders i K b).hom (ketEquiv sectors cylinders i K x) =
      copyEquiv (sector_simple.{w} sectors cylinders i) b x :=
  ketIso_apply sectors cylinders i K _ (copyEquiv (sector_simple.{w} sectors cylinders i) b)
    (fun _ h => copy_other sectors cylinders i κ h) x

@[simp] theorem ketBasisIso_basis (k : κ) :
    sectorMap sectors cylinders i (ketBasisIso sectors cylinders i K b).hom (ketEquiv sectors cylinders i K
      (b k)) =
      ιSum (fun _ : κ => sector sectors i) k := by
  rw [ketBasisIso_apply, copyEquiv_apply]

/-- Replacing the auxiliary Hilbert basis gives a uniquely unitarily
isomorphic realization over the same coefficient space. -/
theorem exists_unique_ket_basis_unitary :
    ∃! u : ketObj sectors i K ≅ sum (fun _ : κ => sector sectors i), u.inv = dagger u.hom ∧
      ∀ x : K.space, sectorMap sectors cylinders i u.hom (ketEquiv sectors cylinders i K x) =
        copyEquiv (sector_simple.{w} sectors cylinders i) b x :=
  exists_unique_ket_unitary sectors cylinders i K _ (copyEquiv (sector_simple.{w} sectors cylinders i) b)
    (fun _ h => copy_other sectors cylinders i κ h)

end Wormholes.TracePairingData.CBU
