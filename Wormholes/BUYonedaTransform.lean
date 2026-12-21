module

public import Wormholes.BUYonedaFunctor

/-!
# Reading a transformation on simple tests

Naturality along the incoming leg X → μ determines the value on every
pure tensor. Thus one operator on each simple multiplicity suffices to
recover the entire transformation.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical WStar.OppositeCategory

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 220000
set_option synthInstance.maxHeartbeats 60000

variable (τ : against sectors cylinders Y ⟶ against sectors cylinders Y')

def component (X : CBU.{w} bordisms partitionFunction traceFolds) : Overlap sectors cylinders X Y →L[ℂ]
    Overlap sectors cylinders X Y' :=
  (pairing sectors cylinders).component τ X

theorem component_natural (f : X ⟶ X') (z : Overlap sectors cylinders X' Y) :
    component sectors cylinders τ X (pre sectors cylinders Y f z) = pre sectors cylinders Y' f
      (component sectors cylinders τ X' z) :=
  (pairing sectors cylinders).component_natural τ f z

/-- The action on a single multiplicity, in its canonical coordinates. -/
def extract (i : sectors.Index) : sectorHilbert sectors cylinders i Y →L[ℂ] sectorHilbert sectors cylinders
    i Y' :=
  (simple sectors cylinders i Y').symm.toLinearIsometry.toContinuousLinearMap.comp
    ((component sectors cylinders τ (sector sectors i)).comp
      (simple sectors cylinders i Y).toLinearIsometry.toContinuousLinearMap)

theorem extract_apply (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y) :
    extract sectors cylinders τ i y =
      (simple sectors cylinders i Y').symm (component sectors cylinders τ (sector sectors i)
        (simple sectors cylinders i Y y)) := rfl

theorem extract_bound (i : sectors.Index) :
    ‖extract sectors cylinders τ i‖ ≤ ‖component sectors cylinders τ (sector sectors i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (extract sectors cylinders τ i)
    (norm_nonneg (component sectors cylinders τ (sector sectors i))) ?_
  intro y
  rw [extract_apply, LinearIsometryEquiv.norm_map]
  exact ((component sectors cylinders τ (sector sectors i)).le_opNorm _).trans_eq
    (congrArg (_ * ·) ((simple sectors cylinders i Y).norm_map y))

theorem pre_simple (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) :
    pre sectors cylinders Y (show X ⟶ sector sectors i from x) (simple sectors cylinders i Y y) =
      pure sectors cylinders i y x := by
  have h : incomingMap (sector_simple sectors cylinders i) (show X ⟶ sector sectors i from x)
      (idLeg sectors cylinders i) = x := Category.comp_id (show X ⟶ sector sectors i from x)
  rw [simple_apply, pre_pure, h]

theorem component_pure (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) :
    component sectors cylinders τ X (pure sectors cylinders i y x) = pure sectors cylinders i
      (extract sectors cylinders τ i y) x := by
  rw [← pre_simple, component_natural, ← pre_simple, extract_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem component_transform (g : Y ⟶ Y') (X : CBU.{w} bordisms partitionFunction traceFolds) :
    component sectors cylinders (transform sectors cylinders g) X = post sectors cylinders X g :=
  (pairing sectors cylinders).component_transform g X

theorem extract_transform (g : Y ⟶ Y') (i : sectors.Index) :
    extract sectors cylinders (transform sectors cylinders g) i = sectorMap sectors cylinders i g := by
  apply ContinuousLinearMap.ext
  intro y
  rw [extract_apply, component_transform, simple_apply, post_pure, ← simple_apply,
    LinearIsometryEquiv.symm_apply_apply]

theorem transform_eq_of_extract {g : Y ⟶ Y'} (h : ∀ i, sectorMap sectors cylinders i g =
    extract sectors cylinders τ i) :
    transform sectors cylinders g = τ := by
  apply (pairing sectors cylinders).component_ext
  intro X
  rw [WStar.Hilbert.Pairing.component_transform]
  change post sectors cylinders X g = component sectors cylinders τ X
  apply ext sectors cylinders
  intro i y x
  rw [post_pure, component_pure, h]

end Overlap
end Wormholes.TracePairingData.CBU
