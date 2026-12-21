module

public import Wormholes.BUSectorOperators
public import Wormholes.OperatorBlocks

/-!
# Uniform norm of the sector operators

Joint faithfulness first gives the C*-algebra norm on endomorphisms.
The C*-identity then handles operators between distinct objects.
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

theorem norm_le_of_blocks (f : X ⟶ Y) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ i, ‖sectorMap sectors cylinders i f‖ ≤ M) : ‖f‖ ≤ M := by
  apply (sq_le_sq₀ (norm_nonneg _) hm).mp
  rw [← cstar_identity]
  change ‖End.of (f ≫ dagger f)‖ ≤ M ^ 2
  apply norm_le_of_faithful_blocks (sectorEnd sectors cylinders X) (sectorEnd_ext sectors cylinders X) _
    (sq_nonneg M)
  intro i
  change ‖sectorMap sectors cylinders i (f ≫ dagger f)‖ ≤ M ^ 2
  rw [sectorMap_comp, sectorMap_dagger, ContinuousLinearMap.norm_adjoint_comp_self, ← pow_two]
  exact (sq_le_sq₀ (norm_nonneg _) hm).mpr (hb i)

theorem norm_le_iff_blocks (f : X ⟶ Y) {M : ℝ} (hm : 0 ≤ M) :
    ‖f‖ ≤ M ↔ ∀ i, ‖sectorMap sectors cylinders i f‖ ≤ M :=
  ⟨fun h i => (sectorMap_norm_le sectors cylinders i f).trans h, norm_le_of_blocks sectors cylinders f hm⟩

open scoped ENNReal

def blockFamily (f : X ⟶ Y) :
    lp (fun i => sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) ∞ :=
  ⟨fun i => sectorMap sectors cylinders i f, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨i, rfl⟩
    exact sectorMap_norm_le sectors cylinders i f⟩⟩

/-- The sector operators as a bounded family. -/
def blocks (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗᵢ[ℂ] lp (fun i => sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i
      Y) ∞ where
  toFun := blockFamily sectors cylinders
  map_add' f g := lp.ext (funext fun i => sectorMap_add sectors cylinders i f g)
  map_smul' c f := lp.ext (funext fun i => sectorMap_smul sectors cylinders i c f)
  norm_map' f := le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg f) (fun i => sectorMap_norm_le sectors cylinders i f))
    (norm_le_of_blocks sectors cylinders f (norm_nonneg _) (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero
      (blockFamily sectors cylinders f) i))

@[simp] theorem blocks_apply (f : X ⟶ Y) (i : sectors.Index) :
    blocks sectors cylinders X Y f i = sectorMap sectors cylinders i f := rfl

end Wormholes.TracePairingData.CBU
