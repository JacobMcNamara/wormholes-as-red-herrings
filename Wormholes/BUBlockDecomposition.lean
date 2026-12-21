module

public import Wormholes.BUBlockFinite
public import Wormholes.BUCompact
public import Wormholes.BUBlockLimit

/-!
# Full operator decomposition of the baby universe category

A uniformly bounded family of operators on the sector Hilbert spaces
has one and only one lift to a morphism. The proof approximates by
finitely many orthogonal occurrences, then uses compactness in the
weak-star topology. The resulting map is independent of the resolution.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

theorem SectorResolution.tendsto_cut (d : SectorResolution X) :
    Tendsto (fun s => weak (d.cut s)) atTop (𝓝 (weak (𝟙 X))) := by
  have he (s : Finset d.occurrences) :
      weak (d.cut s) = ∑ i ∈ s, weak i.val.range :=
    map_sum (weakLinear X X) (fun i : d.occurrences => i.val.range) s
  simp_rw [he]
  exact d.normal

/-- Fullness on bounded families, including zero multiplicities. -/
theorem exists_unique_of_blocks
    (T : ∀ i, sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i, ‖T i‖ ≤ M) :
    ∃! f : X ⟶ Y, ∀ i, sectorMap sectors cylinders i f = T i := by
  obtain ⟨d⟩ := atomic cylinders X
  choose g hg using SectorResolution.finite_blocks sectors cylinders T d
  have hn (s : Finset d.occurrences) : ‖g s‖ ≤ M :=
    SectorResolution.norm_finite_blocks sectors cylinders T d hm hb s (g s) (hg s)
  obtain ⟨f,_,hf⟩ := exists_weak_mapClusterPt g atTop hn
  have h (i : sectors.Index) : sectorMap sectors cylinders i f = T i :=
    sectorMap_of_cluster sectors cylinders d.cut g f d.tendsto_cut hf i (T i) (fun s => hg s i)
  exact ⟨f,h,fun y hy => sectorMap_ext sectors cylinders fun i => (hy i).trans (h i).symm⟩

theorem blocks_surjective (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    Function.Surjective (blocks sectors cylinders X Y) := by
  intro T
  obtain ⟨f,hf,_⟩ := exists_unique_of_blocks sectors cylinders (X := X) (Y := Y) (fun i => T i)
    (norm_nonneg T) (lp.norm_apply_le_norm ENNReal.top_ne_zero T)
  exact ⟨f,lp.ext (funext hf)⟩

/-- Morphisms are precisely the bounded product of the operator spaces. -/
def blockEquiv (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] lp (fun i => sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i
      Y) ∞ :=
  LinearIsometryEquiv.ofSurjective (blocks sectors cylinders X Y) (blocks_surjective sectors cylinders X Y)

@[simp] theorem blockEquiv_apply (f : X ⟶ Y) (i : sectors.Index) :
    blockEquiv sectors cylinders X Y f i = sectorMap sectors cylinders i f := rfl

@[simp] theorem blockEquiv_symm_apply
    (T : lp (fun i => sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) ∞)
      (i : sectors.Index) :
    sectorMap sectors cylinders i ((blockEquiv sectors cylinders X Y).symm T) = T i := by
  rw [← blockEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end Wormholes.TracePairingData.CBU
