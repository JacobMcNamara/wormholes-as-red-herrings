module

public import Wormholes.SectorGeneratorInnerProduct
public import Wormholes.SectorGenerators
public import Wormholes.FiberDensity

/-!
# The extended Hilbert space at ∅ is ℂ

In (9.10) only the ∅-sector contributes to ℋ̃_∅. The chosen unitary
identification of the representative with ∅ gives the vector
`emptyBasisTensor` corresponding to 1 ∈ ℂ in (4.9).
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

namespace Wormholes.TracePairingData.SectorRepresentatives

open BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (cylinders : bordisms.CylinderSemigroup) (spatial : bordisms.SpatialData)

/-- The normalized generator furnished by the chosen unit-sector isomorphism. -/
def emptyBasisTensor : sectors.extendedHilbert cylinders spatial.empty :=
  sectors.basisTensor cylinders (unitBasis cylinders sectors spatial) (sectors.unitIso spatial).hom

@[simp]
theorem emptyBasisTensor_norm : ‖sectors.emptyBasisTensor cylinders spatial‖ = 1 := by
  have hinner : inner ℂ (sectors.emptyBasisTensor cylinders spatial) (sectors.emptyBasisTensor cylinders
    spatial) = 1 := by
    have h := sectors.basisTensor_gram cylinders (unitBasis cylinders sectors spatial)
      (unitBasis cylinders sectors spatial)
      (sectors.unitIso spatial).hom (sectors.unitIso spatial).hom
    rw [ite_eq_left rfl, ← sectors.unitIso_inv, Iso.hom_inv_id, sectors.scalar_id] at h
    exact h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]
  norm_num

private theorem basisTensor_empty_eq_smul {i : sectors.Index} (a : FiberIndex cylinders sectors i)
    (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds spatial.empty) :
    ∃ c : ℂ, sectors.basisTensor cylinders a f = c • sectors.emptyBasisTensor cylinders spatial := by
  by_cases hi : i = sectors.unitIndex spatial
  · subst i
    have hf : f = sectors.scalar cylinders (f ≫ (sectors.unitIso spatial).inv) • (sectors.unitIso
      spatial).hom := by
      have h := congrArg (fun g => g ≫ (sectors.unitIso spatial).hom)
        (sectors.scalar_same cylinders (f ≫ (sectors.unitIso spatial).inv))
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Linear.smul_comp, Category.id_comp] using h
    refine ⟨sectors.scalar cylinders (f ≫ (sectors.unitIso spatial).inv), ?_⟩
    have hgen := congrArg (sectors.basisTensor cylinders a) hf
    rw [sectors.basisTensor_smul, unitBasis_unique sectors a] at hgen
    rw [unitBasis_unique sectors a]
    exact hgen
  · have hf : f = 0 := by
      have h := congrArg (fun g => g ≫ (sectors.unitIso spatial).hom)
        (sectors.separate i (sectors.unitIndex spatial) hi (f ≫ (sectors.unitIso spatial).inv))
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Limits.zero_comp] using h
    exact ⟨0, by rw [hf, sectors.basisTensor_zero, zero_smul]; rfl⟩

/-- The map c ↦ c • `emptyBasisTensor` is an isometry. -/
def unitLine : ℂ →ₗᵢ[ℂ] sectors.extendedHilbert cylinders spatial.empty where
  toLinearMap := LinearMap.toSpanSingleton ℂ (sectors.extendedHilbert cylinders spatial.empty)
    (sectors.emptyBasisTensor cylinders spatial)
  norm_map' c := by
    change ‖c • sectors.emptyBasisTensor cylinders spatial‖ = ‖c‖
    rw [norm_smul, sectors.emptyBasisTensor_norm, mul_one]

theorem unitLine_surjective : Function.Surjective (sectors.unitLine cylinders spatial) := by
  let e := unitLine sectors cylinders spatial
  have hclosed : IsClosed (e.toLinearMap.range : Set (sectors.extendedHilbert cylinders spatial.empty)) :=
    e.isometry.isClosedEmbedding.isClosed_range
  have hspan : Submodule.span ℂ (Set.range (sectors.basic cylinders spatial.empty)) ≤ e.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a,f⟩, rfl⟩
    obtain ⟨c,hc⟩ := basisTensor_empty_eq_smul sectors cylinders spatial a f
    exact ⟨c,hc.symm⟩
  have htop : (⊤ : Submodule ℂ (sectors.extendedHilbert cylinders spatial.empty)) ≤ e.toLinearMap.range := by
    simpa only [sectors.basic_dense cylinders spatial.empty] using
      (Submodule.span ℂ (Set.range (sectors.basic cylinders spatial.empty))).topologicalClosure_minimal hspan
        hclosed
  intro v
  exact htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ (sectors.extendedHilbert cylinders spatial.empty)))

/-- Identify ℋ̃_∅ with ℂ by sending `emptyBasisTensor` to 1. -/
def fiberEmptyUnitary : sectors.extendedHilbert cylinders spatial.empty ≃ₗᵢ[ℂ] ℂ :=
  (LinearIsometryEquiv.ofSurjective (unitLine sectors cylinders spatial)
    (unitLine_surjective sectors cylinders spatial)).symm

@[simp]
theorem fiberEmptyUnitary_symm_one : (sectors.fiberEmptyUnitary cylinders spatial).symm 1 =
    sectors.emptyBasisTensor cylinders spatial := by
  change (1 : ℂ) • sectors.emptyBasisTensor cylinders spatial = sectors.emptyBasisTensor cylinders spatial
  exact one_smul ℂ _

end Wormholes.TracePairingData.SectorRepresentatives
