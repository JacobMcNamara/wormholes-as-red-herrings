module

public import Wormholes.IntrinsicDimension
public import Wormholes.ProjectorNormSum
public import Wormholes.FiniteDecomposition
public import Wormholes.HartleHawkingSector

/-!
# Finite decompositions into μ-sectors

For a Hilbert–Schmidt projector P on B, decompose P as an orthogonal
sum of minimal projectors. Identify each image unitarily with the
corresponding representative μ. This is a decomposition of im(P)
as in (7.55). The sum of the dimensions d_μ, with multiplicity, is
the squared Hilbert–Schmidt norm of P.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace SectorRepresentatives

/-- d_μ ∈ ℝ from the trace of the minimal projector representing μ. -/
def sectorDimension (μ : sectors.Index) : ℝ := (sectors.rep μ).dimension cylinders (sectors.minimal μ)

theorem sectorDimension_ge_one (i : sectors.Index) : 1 ≤ sectors.sectorDimension cylinders i :=
  (sectors.rep i).dimension_ge_one cylinders (sectors.minimal i)

theorem sectorDimension_unit (spatial : bordisms.SpatialData) : sectors.sectorDimension cylinders
    (sectors.unitIndex spatial) = 1 := by
  have h : regularL partitionFunction traceFolds (spatial.emptyKet partitionFunction) =
    (identityProjector partitionFunction traceFolds spatial.empty).projector := by
    funext A
    apply ContinuousLinearMap.ext
    exact spatial.unit_left partitionFunction traceFolds
  rw [sectorDimension, ProjectorImage.dimension_iso cylinders _ (spatial.empty_isMinimal partitionFunction
    traceFolds)
    (sectors.unitIso spatial) (sectors.unitIso_inv spatial), ProjectorImage.dimension_eq cylinders _ _ _ h]
  change ‖spatial.emptyKet partitionFunction‖ ^ 2 = 1
  rw [spatial.emptyKet_norm, one_pow]

/-- Orthogonal resolution with one representative label per occurrence.
Different occurrences of the same label are retained. -/
structure Resolution (Y : ProjectorImage bordisms partitionFunction traceFolds) where
  pieces : Finset (bordisms.LeftFamily partitionFunction Y.obj Y.obj)
  minimal : ∀ p ∈ pieces, MinimalProjector partitionFunction traceFolds p ∧ Under p Y.projector
  orthogonal : (pieces : Set (bordisms.LeftFamily partitionFunction Y.obj Y.obj)).Pairwise Orthogonal
  total : ∑ p ∈ pieces, p = Y.projector
  label : pieces → sectors.Index
  iso : ∀ p : pieces, sectors.rep (label p) ≅
    (⟨Y.obj, p.val, (minimal _ p.property).1.1⟩ : ProjectorImage bordisms partitionFunction traceFolds)
  dagger : ∀ p, (iso p).inv = imageDagger partitionFunction traceFolds (iso p).hom

theorem exists_resolution (Y : ProjectorImage bordisms partitionFunction traceFolds)
    (a : bordisms.HSHom partitionFunction Y.obj Y.obj) (ha : regularL partitionFunction traceFolds a =
      Y.projector) :
    Nonempty (sectors.Resolution Y) := by
  obtain ⟨s, hs, ho, hsum⟩ := finite_decomposition_of_regular partitionFunction traceFolds Y.isProjector ha
  let V (p : s) : ProjectorImage bordisms partitionFunction traceFolds := ⟨Y.obj, p.val, (hs _ p.property).1.1⟩
  choose i e he using fun p : s => sectors.covers (V p) (hs _ p.property).1
  exact ⟨⟨s, hs, ho, hsum, i, e, he⟩⟩

namespace Resolution

variable {sectors} {Y : ProjectorImage bordisms partitionFunction traceFolds} (resolution : sectors.Resolution Y)

/-- Total weight is independent of the chosen resolution. -/
theorem sum_sectorDimensions (a : bordisms.HSHom partitionFunction Y.obj Y.obj)
    (ha : regularL partitionFunction traceFolds a = Y.projector) :
    ∑ p : resolution.pieces, sectors.sectorDimension cylinders (resolution.label p) = ‖a‖ ^ 2 := by
  rw [norm_sq_eq_sum_projection partitionFunction traceFolds cylinders Y.isProjector ha resolution.pieces
    resolution.minimal resolution.orthogonal resolution.total,
    ← Finset.sum_coe_sort resolution.pieces (fun p => ‖p Y.obj a‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  let V : ProjectorImage bordisms partitionFunction traceFolds := ⟨Y.obj, p.val,
    (resolution.minimal _ p.property).1.1⟩
  have hV : V.IsMinimal := (resolution.minimal _ p.property).1
  have h := projector_subvector partitionFunction traceFolds hV.1 (resolution.minimal _ p.property).2
    Y.isProjector ha
  exact (ProjectorImage.dimension_iso cylinders (sectors.minimal _) hV (resolution.iso p)
    (resolution.dagger p)).trans
    (V.dimension_eq cylinders hV _ h)

/-- The finite list of labels occurring with nonzero multiplicity. -/
def support : Finset sectors.Index := Finset.univ.image resolution.label

def multiplicity (i : sectors.Index) : ℕ :=
  (Finset.univ.filter fun p => resolution.label p = i).card

theorem mem_support_iff (i : sectors.Index) : i ∈ resolution.support ↔ 0 < resolution.multiplicity i := by
  simp [support, multiplicity, Finset.card_pos, Finset.Nonempty]

theorem sum_multiplicity (f : sectors.Index → ℝ) :
    ∑ i ∈ resolution.support, (resolution.multiplicity i : ℝ) * f i =
      ∑ p : resolution.pieces, f (resolution.label p) := by
  have h : ∀ p ∈ (Finset.univ : Finset resolution.pieces), resolution.label p ∈ resolution.support :=
    fun p hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro i _
  unfold multiplicity
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2.symm

end Resolution
end SectorRepresentatives
end Wormholes.TracePairingData
