module

public import Wormholes.BUSectorOperators
public import Wormholes.BUSectorParseval

/-!
# Sector operators of weak-star cluster arrows

Weak-star convergence to the identity on the input side determines every
matrix coefficient of a compatible family in each sector. Continuity of the
sector coefficients therefore identifies the block of any cluster arrow.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- Each block matrix coefficient is continuous in the weak-star topology. -/
theorem continuous_blockCoeff (i : sectors.Index) (x : sectorHilbert sectors cylinders i X)
    (y : sectorHilbert sectors cylinders i Y) :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) =>
      inner ℂ y (sectorMap sectors cylinders i (fromWeak φ) x)) :=
  sectorCoeff_continuous (X := X) (Y := Y) (sector_simple.{w} sectors cylinders i) x y

/-- The prescribed block survives passage to any weak-star cluster arrow
when the input operators converge weak-star to the identity. -/
theorem sectorMap_of_cluster {α : Type*} {ℓ : Filter α}
    (p : α → (X ⟶ X)) (g : α → (X ⟶ Y)) (f : X ⟶ Y)
    (hp : Tendsto (fun a => weak (p a)) ℓ (𝓝 (weak (𝟙 X))))
    (hf : MapClusterPt (weak f) ℓ (fun a => weak (g a)))
    (i : sectors.Index) (T : sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y)
    (he : ∀ a, sectorMap sectors cylinders i (g a) = T.comp (sectorMap sectors cylinders i (p a))) :
    sectorMap sectors cylinders i f = T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have hc := hf.continuousAt_comp (continuous_blockCoeff sectors cylinders i x y).continuousAt
  simp only [Function.comp_def, fromWeak_weak, he, ContinuousLinearMap.comp_apply] at hc
  have ht := (continuous_blockCoeff sectors cylinders i x (T.adjoint y)).continuousAt.tendsto.comp hp
  simp only [Function.comp_def, fromWeak_weak, sectorMap_id, ContinuousLinearMap.id_apply,
    T.adjoint_inner_left] at ht
  exact eq_of_nhds_neBot (hc.clusterPt.mono ht)

end Wormholes.TracePairingData.CBU
