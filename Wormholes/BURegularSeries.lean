module

public import Wormholes.BURegularSupport
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUMatrixProduct
public import Wormholes.TFDOrthogonal

/-!
# Orthogonal sums of Hilbert–Schmidt morphisms

Decompose the target into simple objects. The components of a
Hilbert–Schmidt morphism are orthogonal and sum to it in the
Hilbert–Schmidt norm. Summability follows from Bessel's inequality,
and normality of composition identifies the sum.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

open Filter
open scoped Topology
namespace SectorResolution

theorem range_sum_eq {X Y : CBU.{w} bordisms partitionFunction traceFolds} (d : SectorResolution Y) {f g : X ⟶ Y}
    (hs : HasSum (fun i : d.occurrences => f ≫ i.val.range) g) : g = f := by
  have hw : HasSum (fun i : d.occurrences => weak (f ≫ i.val.range)) (weak f) := by
    simpa only [Category.comp_id] using hasSum_weak_comp f (𝟙 _) d.normal
  have hc : Continuous (fun h : X ⟶ Y => weak h) :=
    NormedSpace.Dual.toWeakDual_continuous.comp (homDual X Y).continuous
  have ht : Tendsto (fun s : Finset d.occurrences => weak (∑ i ∈ s, f ≫ i.val.range))
      atTop (𝓝 (weak g)) := hc.continuousAt.tendsto.comp hs
  exact (Function.LeftInverse.injective (show Function.LeftInverse fromWeak
    (fun h : X ⟶ Y => weak h) from fun _ => fromWeak_weak _))
    (tendsto_nhds_unique ht (hasSum_weak_iff_weak_sum.mp hw))

variable (d : SectorResolution (ofProjector.{w} (identityProjector partitionFunction traceFolds B)))
  (f : ofProjector.{w} (identityProjector partitionFunction traceFolds A) ⟶ ofProjector (identityProjector
    partitionFunction traceFolds B))

theorem component_orthogonal (i j : d.occurrences) (h : i ≠ j) :
    inner ℂ (i.val.component cylinders f) (j.val.component cylinders f) = 0 := by
  have hji := d.orthogonal j.property i.property (fun he => h (Subtype.ext he.symm))
  refine (i.val.component_inner cylinders f (z := 0) ?_).trans (inner_zero_right _)
  rw [SectorIn.component_regular, Category.assoc, hji.range_comp, Limits.comp_zero, map_zero]

theorem regularMap_of_hasSum {x : bordisms.HSHom partitionFunction A B}
    (hs : HasSum (fun i : d.occurrences => i.val.component cylinders f) x) :
    regularMap.{w} partitionFunction traceFolds A B x = f := by
  apply d.range_sum_eq
  have h := (regularMap.{w} partitionFunction traceFolds A B).hasSum hs
  simpa only [Function.comp_def, SectorIn.component_regular] using h

theorem hasSum_component (x : bordisms.HSHom partitionFunction A B) :
    HasSum (fun i : d.occurrences => i.val.component cylinders (regularMap partitionFunction traceFolds A B
      x)) x := by
  let q := regularMap.{w} partitionFunction traceFolds A B x
  have hs := HilbertSum.summable_of_orthogonal_components _ x (d.component_orthogonal cylinders q)
    (fun i => i.val.component_inner cylinders q (i.val.component_regular cylinders q).symm)
  obtain ⟨y,hy⟩ := hs
  have he : y = x := regularMap_injective.{w} cylinders partitionFunction traceFolds A B
    (d.regularMap_of_hasSum cylinders q hy)
  subst y
  exact hy

end SectorResolution

end Wormholes.TracePairingData.CBU
