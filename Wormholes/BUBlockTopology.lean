module

public import Wormholes.BUBlockLimit
public import Wormholes.BUCompact

/-!
# Weak-star convergence on bounded families detected by the simple sectors

Continuity gives convergence of each block coefficient. In the reverse
direction every weak-star cluster point must give the specified operator
on every block. The sectors separate arrows, so compactness of the closed
norm ball implies convergence along the original filter.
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
  {α : Type*} {ℓ : Filter α} {g : α → (X ⟶ Y)} {f : X ⟶ Y}

/-- The forward implication needs no norm bound. -/
theorem tendsto_blockCoeff (h : Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)))
    (i : sectors.Index) (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders i Y) :
    Tendsto (fun a => inner ℂ y (sectorMap sectors cylinders i (g a) x)) ℓ
      (𝓝 (inner ℂ y (sectorMap sectors cylinders i f x))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (continuous_blockCoeff sectors cylinders i x y).continuousAt.tendsto.comp h

/-- The limits of the block coefficients uniquely determine any existing
weak-star cluster point. -/
theorem weak_cluster_eq_of_blockCoeff {φ : WeakDual ℂ (Predual X Y)}
    (hc : MapClusterPt φ ℓ (fun a => weak (g a)))
    (h : ∀ (i : sectors.Index) (x : sectorHilbert sectors cylinders i X)
      (y : sectorHilbert sectors cylinders i Y),
      Tendsto (fun a => inner ℂ y (sectorMap sectors cylinders i (g a) x)) ℓ
        (𝓝 (inner ℂ y (sectorMap sectors cylinders i f x)))) :
    φ = weak f := by
  have he : fromWeak φ = f := by
    apply sectorMap_ext sectors cylinders
    intro i
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have hy := hc.continuousAt_comp (continuous_blockCoeff sectors cylinders i x y).continuousAt
    simp only [Function.comp_def, fromWeak_weak] at hy
    exact eq_of_nhds_neBot (hy.clusterPt.mono (h i x y))
  exact (weak_fromWeak φ).symm.trans (congrArg weak he)

/-- An eventual uniform bound suffices for the converse along any filter. -/
theorem tendsto_weak_of_blockCoeff {M : ℝ} (hb : ∀ᶠ a in ℓ, ‖g a‖ ≤ M)
    (h : ∀ (i : sectors.Index) (x : sectorHilbert sectors cylinders i X)
      (y : sectorHilbert sectors cylinders i Y),
      Tendsto (fun a => inner ℂ y (sectorMap sectors cylinders i (g a) x)) ℓ
        (𝓝 (inner ℂ y (sectorMap sectors cylinders i f x)))) :
    Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)) := by
  apply (isCompact_weak_ball X Y M).tendsto_nhds_of_unique_mapClusterPt
  · simpa only [Set.mem_ofPred_eq, fromWeak_weak] using hb
  · intro φ _ hc
    exact weak_cluster_eq_of_blockCoeff sectors cylinders hc h

/-- On uniformly bounded families, weak-star convergence is exactly weak
operator convergence in every simple sector. -/
theorem tendsto_weak_iff_blockCoeff {M : ℝ} (hb : ∀ a, ‖g a‖ ≤ M) :
    Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)) ↔
      ∀ (i : sectors.Index) (x : sectorHilbert sectors cylinders i X) (y : sectorHilbert sectors cylinders i Y),
        Tendsto (fun a => inner ℂ y (sectorMap sectors cylinders i (g a) x)) ℓ
          (𝓝 (inner ℂ y (sectorMap sectors cylinders i f x))) :=
  ⟨tendsto_blockCoeff sectors cylinders, tendsto_weak_of_blockCoeff sectors cylinders (Eventually.of_forall hb)⟩

end Wormholes.TracePairingData.CBU
