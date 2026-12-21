module

public import Wormholes.BUYonedaAction
public import Wormholes.BUSectorParseval

/-!
# Matrix coefficients on pure overlaps

Each pure-vector coefficient factors through a single sector coefficient.
For an incoming leg the scalar is the composite obtained by taking daggers
of both test legs and keeping the variable arrow unchanged.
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

theorem incoming_coeff (i : sectors.Index) (x : incomingSectorHilbert sectors cylinders i X')
    (z : incomingSectorHilbert sectors cylinders i X)
    (f : X ⟶ X') :
    inner ℂ z (incomingMap (sector_simple sectors cylinders i) f x) =
      sectorCoeff (sector_simple sectors cylinders i) (dagger z) (dagger x) f := by
  let h := sector_simple.{w} sectors cylinders i
  apply smul_left_injective ℂ h.1
  have e := sectorGram_spec h (dagger x) (dagger z ≫ f)
  rw [dagger_dagger x] at e
  exact (incoming_spec h z (incomingMap h f x)).symm.trans
    ((Category.assoc (dagger z) f x).symm.trans e)

theorem continuous_pre_coeff (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X') (z : Overlap sectors cylinders X Y) :
    Continuous (fun φ : WeakDual ℂ (Predual X X') =>
      inner ℂ z (pre sectors cylinders Y (fromWeak φ) (pure sectors cylinders i y x))) := by
  let k : incomingSectorHilbert sectors cylinders i X →L[ℂ] Overlap sectors cylinders X Y :=
    (lp.singleContinuousLinearMap ℂ
      (fun j => HilbertTensor (sectorHilbert sectors cylinders j Y) (incomingSectorHilbert sectors cylinders
        j X)) 2 i).comp
        (HilbertTensor.pure y)
  refine (sectorCoeff_continuous (sector_simple sectors cylinders i)
    (dagger (k.adjoint z)) (dagger x)).congr ?_
  intro φ
  rw [pre_pure, ← incoming_coeff]
  exact k.adjoint_inner_left (incomingMap (sector_simple sectors cylinders i) (fromWeak φ) x) z

theorem continuous_post_coeff (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) (z : Overlap sectors cylinders X Y') :
    Continuous (fun φ : WeakDual ℂ (Predual Y Y') =>
      inner ℂ z (post sectors cylinders X (fromWeak φ) (pure sectors cylinders i y x))) := by
  let k : sectorHilbert sectors cylinders i Y' →L[ℂ] Overlap sectors cylinders X Y' :=
    (lp.singleContinuousLinearMap ℂ
      (fun j => HilbertTensor (sectorHilbert sectors cylinders j Y')
        (incomingSectorHilbert sectors cylinders j X)) 2 i).comp
        (HilbertTensor.pure.flip x)
  refine (sectorCoeff_continuous (sector_simple sectors cylinders i) y (k.adjoint z)).congr ?_
  intro φ
  rw [post_pure]
  exact k.adjoint_inner_left (sectorMap sectors cylinders i (fromWeak φ) y) z

end Overlap
end Wormholes.TracePairingData.CBU
