module

public import Wormholes.SectorGeneratorInnerProduct
public import Wormholes.SectorGenerators

/-!
# Density of states from simple representatives
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- Every vector supported on a single coordinate is a scalar multiple of
a generator from that same simple sector. -/
theorem single_basic (A : Obj) (d : sectors.SectorFiberIndex cylinders)
    (x : sectors.HSFromSector cylinders d.1 A) :
    (lp.single 2 d x : sectors.extendedHilbert cylinders A) =
      (‖(repHSProjector cylinders sectors d.1).ket‖ : ℂ) • sectors.basic cylinders A
        ⟨d.1,d.2,sectors.sectorMorphism cylinders x⟩ := by
  have hc : (‖(repHSProjector cylinders sectors d.1).ket‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders d.1)
  unfold basic basisTensor
  erw [sectorKet_sectorMorphism]
  let c : ℂ := ‖(repHSProjector cylinders sectors d.1).ket‖
  change (lp.single 2 d x : sectors.extendedHilbert cylinders A) = c • (lp.single 2 d (c⁻¹ • x) :
    sectors.extendedHilbert cylinders A)
  rw [← lp.single_smul, smul_inv_smul₀ hc]

theorem basic_dense (A : Obj) :
    (Submodule.span ℂ (Set.range (sectors.basic cylinders A))).topologicalClosure = ⊤ := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mp
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top x)
  apply Filter.Eventually.of_forall
  intro t
  refine Submodule.sum_mem _ (fun d _ => ?_)
  rw [sectors.single_basic cylinders A d (x d)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)

/-- Check bounded linear maps on single arrows. -/
theorem basic_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : sectors.extendedHilbert cylinders A →L[ℂ] E} (h : ∀ d, f (sectors.basic cylinders A d) =
      g (sectors.basic cylinders A d)) :
    f = g := by
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (sectors.basic_dense cylinders A))
  rintro _ ⟨_,rfl⟩
  apply h

end SectorRepresentatives
end Wormholes.TracePairingData
