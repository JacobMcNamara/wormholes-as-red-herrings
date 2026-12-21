module

public import Wormholes.BUBlockDecomposition

/-!
# Lifting one operator and detecting arrows on a single sector

Only the specified coordinate acts nontrivially. When the source is
supported on this sector, this lifting inverts the whole action on Hom.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

variable (i : sectors.Index)

/-- Extend an operator on a single sector by zero on every other one. -/
theorem exists_single_block (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) :
    ∃ f : X ⟶ Y, sectorMap sectors cylinders i f = T ∧ ∀ j, j ≠ i → sectorMap sectors cylinders j f = 0 := by
  classical
  let A : ∀ j, sectorHilbert sectors cylinders j X →L[ℂ] sectorHilbert sectors cylinders j Y := Pi.single i T
  have hi : A i = T := by simp [A]
  have hj (j) (h : j ≠ i) : A j = 0 := by simp [A, h]
  have hn (j) : ‖A j‖ ≤ ‖T‖ := by
    by_cases h : j = i
    · rw [h, hi]
    · rw [hj j h, norm_zero]
      exact norm_nonneg _
  obtain ⟨f,hf,_⟩ := exists_unique_of_blocks sectors cylinders A (norm_nonneg _) hn
  exact ⟨f,(hf i).trans hi,fun j h => (hf j).trans (hj j h)⟩

def singleBlock (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) : X ⟶ Y :=
  (exists_single_block sectors cylinders i T).choose

@[simp] theorem sectorMap_singleBlock (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) :
    sectorMap sectors cylinders i (singleBlock sectors cylinders i T) = T :=
  (exists_single_block sectors cylinders i T).choose_spec.1

theorem sectorMap_singleBlock_ne (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders
    i Y)
    {j : sectors.Index} (h : j ≠ i) : sectorMap sectors cylinders j (singleBlock sectors cylinders i T) = 0 :=
  (exists_single_block sectors cylinders i T).choose_spec.2 j h

@[simp] theorem norm_singleBlock (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) :
    ‖singleBlock sectors cylinders i T‖ = ‖T‖ := by
  apply le_antisymm
  · apply norm_le_of_blocks sectors cylinders _ (norm_nonneg _)
    intro j
    by_cases h : j = i
    · rw [h, sectorMap_singleBlock]
    · rw [sectorMap_singleBlock_ne _ _ _ _ h, norm_zero]
      exact norm_nonneg _
  · simpa only [sectorMap_singleBlock] using sectorMap_norm_le sectors cylinders i (singleBlock sectors
      cylinders i T)

theorem singleBlock_dagger (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) :
    dagger (singleBlock sectors cylinders i T) = singleBlock sectors cylinders i T.adjoint := by
  apply sectorMap_ext sectors cylinders
  intro j
  rw [sectorMap_dagger]
  by_cases h : j = i
  · rw [h, sectorMap_singleBlock, sectorMap_singleBlock]
  · rw [sectorMap_singleBlock_ne _ _ _ _ h, sectorMap_singleBlock_ne _ _ _ _ h, map_zero]

theorem sectorMap_ext_of_support (ho : ∀ j, j ≠ i → Subsingleton (sectorHilbert sectors cylinders j X))
    {f g : X ⟶ Y} (h : sectorMap sectors cylinders i f = sectorMap sectors cylinders i g) : f = g := by
  apply sectorMap_ext sectors cylinders
  intro j
  by_cases he : j = i
  · exact he ▸ h
  · let := ho j he
    apply ContinuousLinearMap.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]

end Wormholes.TracePairingData.CBU
