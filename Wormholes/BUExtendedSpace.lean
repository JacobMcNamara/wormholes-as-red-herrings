module

public import Wormholes.BUSectorOperators
public import Wormholes.ExtendedHilbertSpace
public import Wormholes.LpOperator

/-!
# The extended Hilbert space for an object X ∈ 𝒞_BU

The direct sum (9.10) makes sense for any X, using
ℋ_X^μ = ⟨⟨μ | X⟩⟩. Use the standard basis of ℂ^{d_μ} to
write 𝒵(X) as ⨁_{μ,a} ℋ_X^μ. The action of a morphism
is postcomposition on the first factor and the identity on
the second. No tensorator has been chosen at this step.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- 𝒵(X) = ⨁_μ ℋ_X^μ ⊗ ℂ^{d_μ}, the extension of (9.10) to 𝒞_BU. -/
abbrev extendedSpace (X : CBU.{w} bordisms partitionFunction traceFolds) :=
  lp (fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 X) 2

theorem extendedMap_bound (f : X ⟶ Y) :
    ∃ M : ℝ, ∀ d : sectors.SectorFiberIndex cylinders, ‖sectorMap sectors cylinders d.1 f‖ ≤ M :=
  ⟨‖f‖, fun d => sectorMap_norm_le sectors cylinders d.1 f⟩

/-- 𝒵(f) acts on ℋ_X^μ by x ↦ f ∘ x and on ℂ^{d_μ} by the identity. -/
def extendedMap (f : X ⟶ Y) : extendedSpace sectors cylinders X →L[ℂ] extendedSpace sectors cylinders Y :=
  lpMap (fun d : sectors.SectorFiberIndex cylinders => sectorMap sectors cylinders d.1 f)
    (extendedMap_bound sectors cylinders f)

theorem extendedMap_apply (f : X ⟶ Y) (x : extendedSpace sectors cylinders X)
    (d : sectors.SectorFiberIndex cylinders) :
    extendedMap sectors cylinders f x d = sectorMap sectors cylinders d.1 f (x d) := rfl

theorem extendedMap_single (f : X ⟶ Y) (d : sectors.SectorFiberIndex cylinders)
    (x : sectorHilbert sectors cylinders d.1 X) :
    extendedMap sectors cylinders f (lp.single 2 d x) = lp.single 2 d (sectorMap sectors cylinders d.1 f x) :=
  lpMap_single (E := fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 X)
    (targetSpaces := fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 Y)
    (fun d => sectorMap sectors cylinders d.1 f) (extendedMap_bound sectors cylinders f) d x

theorem extendedMap_norm_le (f : X ⟶ Y) : ‖extendedMap sectors cylinders f‖ ≤ ‖f‖ :=
  lpMap_norm_le _ (extendedMap_bound sectors cylinders f) (norm_nonneg f)
    (fun d => sectorMap_norm_le sectors cylinders d.1 f)

end Wormholes.TracePairingData.CBU
