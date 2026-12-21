module

public import Wormholes.BUYoneda
public import Wormholes.BUYonedaPairs

/-!
# Evaluating the overlap on a simple object

An incoming leg from a simple representative vanishes off its own
sector and is scalar on that sector. Thus the overlap with the simple
representative recovers its multiplicity isometrically.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

theorem ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f g : Overlap sectors cylinders X Y →L[ℂ] G}
    (h : ∀ i (y : sectorHilbert sectors cylinders i Y) (x : incomingSectorHilbert sectors cylinders i X),
      f (pure sectors cylinders i y x) = g (pure sectors cylinders i y x)) : f = g :=
  singlePureTensor_ext_clm (E := fun i => sectorHilbert sectors cylinders i Y)
    (F := fun i => incomingSectorHilbert sectors cylinders i X) (f := f) (g := g) h

def idLeg (i : sectors.Index) : incomingSectorHilbert.{w} sectors cylinders i (sector sectors i) := 𝟙 _

/-- Place the identity on the incoming leg. -/
def simpleIn (i : sectors.Index) (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    sectorHilbert sectors cylinders i Y →ₗᵢ[ℂ] Overlap sectors cylinders (sector sectors i) Y where
  toLinearMap :=
    (lp.lsingle 2 i).comp
      ((HilbertTensor.pure (E := sectorHilbert sectors cylinders i Y)
        (F := incomingSectorHilbert sectors cylinders i (sector sectors i))).flip (idLeg sectors cylinders
          i)).toLinearMap
  norm_map' y := by
    change ‖pure sectors cylinders i y (idLeg sectors cylinders i)‖ = ‖y‖
    rw [norm_pure]
    have hn : ‖idLeg.{w} sectors cylinders i‖ = 1 := (sector_simple sectors cylinders i).id_norm
    rw [hn, mul_one]

theorem simpleIn_surjective (i : sectors.Index) (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    Function.Surjective (simpleIn sectors cylinders i Y) := by
  refine singlePureTensor_range (E := fun j => sectorHilbert sectors cylinders j Y)
    (F := fun j => incomingSectorHilbert sectors cylinders j (sector sectors i))
      (simpleIn sectors cylinders i Y) ?_
  intro j y x
  by_cases e : i = j
  · subst j
    obtain ⟨c,hc⟩ := (sector_simple sectors cylinders i).2 x
    refine ⟨c • y, ?_⟩
    change pure sectors cylinders i (c • y) (idLeg sectors cylinders i) = pure sectors cylinders i y x
    let u : incomingSectorHilbert sectors cylinders i (sector sectors i) := idLeg sectors cylinders i
    have hc' : x = c • u := hc
    rw [hc', pure, pure, map_smul, smul_apply, map_smul]
  · refine ⟨0, ?_⟩
    have hx : x = (0 : incomingSectorHilbert sectors cylinders j (sector sectors i)) :=
      sector_orthogonal sectors e x
    rw [map_zero, hx, map_zero, lp.single_zero]

/-- Evaluating the overlap on a simple object gives its outgoing multiplicity. -/
def simple (i : sectors.Index) (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    sectorHilbert sectors cylinders i Y ≃ₗᵢ[ℂ] Overlap sectors cylinders (sector sectors i) Y :=
  LinearIsometryEquiv.ofSurjective (simpleIn sectors cylinders i Y) (simpleIn_surjective sectors cylinders i Y)

theorem simple_apply (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y) :
    simple sectors cylinders i Y y = pure sectors cylinders i y (idLeg sectors cylinders i) := rfl

end Overlap
end Wormholes.TracePairingData.CBU
