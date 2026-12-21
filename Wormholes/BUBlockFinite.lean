module

public import Wormholes.BUBlockNorm
public import Wormholes.BUFiniteRanges

/-!
# Finite approximations to a family of operators on multiplicities

On one occurrence of a simple object, apply the prescribed operator to
the inclusion itself. Schur's lemma makes this agree with the desired
action on the entire range projection. Finite sums retain the original
common norm bound by orthogonality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

variable (T : ∀ i, sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y)

/-- Linearity and the zero Hom spaces between distinct sectors force
naturality in the simple argument. -/
theorem blocks_on_simples (i j : sectors.Index) (a : sector.{w} sectors i ⟶ sector sectors j)
    (u : sector sectors j ⟶ X) :
    a ≫ T j u = T i (a ≫ u) := by
  by_cases h : i = j
  · subst j
    obtain ⟨c,hc⟩ := (sector_simple.{w} sectors cylinders i).2 a
    erw [hc, Linear.smul_comp, Linear.smul_comp, Category.id_comp, Category.id_comp]
    exact (map_smul (T i) c u).symm
  · erw [sector_orthogonal sectors h a, zero_comp, zero_comp]
    exact (map_zero (T i)).symm

theorem blocks_on_occurrence (v : SectorIn X) :
    ∃ f : X ⟶ Y, ∀ i, sectorMap sectors cylinders i f = (T i).comp (sectorMap sectors cylinders i v.range) := by
  obtain ⟨j,e,he⟩ := sector_covers_minimal.{w} sectors v.obj v.minimal
  let u := e.hom ≫ v.inclusion
  have hr : v.range = dagger u ≫ u := by
    dsimp only [u, SectorIn.range]
    rw [dagger_comp, ← he, Category.assoc, Iso.inv_hom_id_assoc]
  refine ⟨dagger u ≫ T j u, fun i => ContinuousLinearMap.ext fun x => ?_⟩
  change x ≫ dagger u ≫ T j u = T i (x ≫ v.range)
  erw [hr, ← Category.assoc x (dagger u) (T j u), ← Category.assoc x (dagger u) u]
  exact blocks_on_simples sectors cylinders T i j (x ≫ dagger u) u

namespace SectorResolution

variable (d : SectorResolution X)

def cut (s : Finset d.occurrences) : X ⟶ X := ∑ v ∈ s, v.val.range

theorem norm_cut_le (s : Finset d.occurrences) : ‖d.cut s‖ ≤ 1 := by
  have hp := orthogonal_partial_projector (fun v : d.occurrences => v.val.range)
    (fun v => v.val.idempotent) (fun v => v.val.self)
    (fun i j hij => (d.orthogonal i.property j.property
      (fun h => hij (Subtype.ext h))).range_comp) s
  exact projector_norm_le _ hp.1 hp.2

theorem finite_blocks (s : Finset d.occurrences) :
    ∃ f : X ⟶ Y, ∀ i, sectorMap sectors cylinders i f = (T i).comp (sectorMap sectors cylinders i
      (d.cut s)) := by
  classical
  unfold cut
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun i => ?_⟩
    have hz (V : CBU.{w} bordisms partitionFunction traceFolds) : sectorMap sectors cylinders i (0 : X ⟶
      V) = 0 :=
      (sectorFunctor (sector_simple.{w} sectors cylinders i)).map_zero X V
    rw [Finset.sum_empty, hz, hz, ContinuousLinearMap.comp_zero]
  | @insert v s hv ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨f,hf⟩ := blocks_on_occurrence sectors cylinders T v.val
    exact ⟨f + g, fun i => by
      rw [Finset.sum_insert hv, sectorMap_add, sectorMap_add, ContinuousLinearMap.comp_add, hf, hg]⟩

theorem norm_finite_blocks {M : ℝ} (hm : 0 ≤ M) (hb : ∀ i, ‖T i‖ ≤ M)
    (s : Finset d.occurrences) (f : X ⟶ Y)
    (hf : ∀ i, sectorMap sectors cylinders i f = (T i).comp (sectorMap sectors cylinders i (d.cut s))) :
    ‖f‖ ≤ M := by
  apply norm_le_of_blocks sectors cylinders f hm
  intro i
  rw [hf]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul (hb i) ((sectorMap_norm_le sectors cylinders i _).trans (d.norm_cut_le s))
      (norm_nonneg _) hm).trans_eq (mul_one M))

end SectorResolution
end Wormholes.TracePairingData.CBU
