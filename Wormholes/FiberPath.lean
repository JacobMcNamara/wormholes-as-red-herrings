module

public import Wormholes.FiberChannel
public import Wormholes.PathExpansion

/-!
# Computing the two completed products on a triple of arrows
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

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1300000
attribute [local irreducible] fiberPure SectorRepresentatives.basisTensor tensoratorComponent

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)
local notation "Out" => sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
  symmetricLaws.coherent.gluing
variable {k : sectors.Index} {V : ProjectorImage bordisms partitionFunction traceFolds}
  (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (c : FiberIndex cylinders sectors k)
  (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y) (h : sectors.rep k ⟶ V)
local notation "π₀" => symmetricLaws.fiberPure sectors tensorators
local notation "tm₀" => symmetricLaws.tensorMap

theorem fiberPure_pathL (s : Finset sectors.Index)
    (hs : ∀ p : symmetricLaws.LeftPaths sectors i j k, symmetricLaws.leftLabel sectors i j k p ∈ s) :
    π₀ (disjointUnion.obj X.obj Y.obj) V.obj (π₀ X.obj Y.obj (sectors.basisTensor cylinders a f)
      (sectors.basisTensor cylinders b g)) (sectors.basisTensor cylinders c h) =
      ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, sectors.basisTensor cylinders z
        (symmetricLaws.pathL sectors tensorators i j k a b c m z ≫ tm₀ (tm₀ f g) h) := by
  let d := fun r : Out i j => (symmetricLaws.entryIndex sectors i j r.1 r.2 a b).eval tensorators
  let F₀ : Out i j → (m : sectors.Index) → FiberIndex cylinders sectors m → sectors.extendedHilbert cylinders
    (disjointUnion.obj (disjointUnion.obj X.obj Y.obj) V.obj) :=
    fun r m z =>
    sectors.basisTensor cylinders z (symmetricLaws.tensoratorComponent sectors tensorators
      (symmetricLaws.outputSector sectors i j r.1) k r.2 c m z ≫ tm₀ ((symmetricLaws.fusionDecomposition
      sectors i j).incl r.1 ≫ tm₀ f g) h)
  have h₀ (r : Out i j) :
    π₀ (disjointUnion.obj X.obj Y.obj) V.obj (symmetricLaws.fusionSummandVector sectors f g r)
      (sectors.basisTensor cylinders c h) =
    ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, F₀ r m z :=
    symmetricLaws.fiberPure_tensoratorComponents sectors tensorators r.2 c ((symmetricLaws.fusionDecomposition
      sectors i j).incl r.1 ≫ tm₀ f g) h s (fun p => hs ⟨r.1,p⟩)
  trans ∑ r : Out i j, d r • (π₀ (disjointUnion.obj X.obj Y.obj) V.obj (symmetricLaws.fusionSummandVector
    sectors f g r) (sectors.basisTensor cylinders c h))
  · rw [symmetricLaws.fiberPure_basisTensor sectors tensorators a b f g, tensoratorOnBasis]
    simp only [map_sum, map_smul, sum_apply, smul_apply, d]
  trans ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, ∑ r : Out i j, d r • F₀ r m z
  · simp_rw [h₀, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_sigma, symmetricLaws.pathL_expand]
    simp only [Preadditive.sum_comp, Linear.smul_comp, sectors.basisTensor_sum, sectors.basisTensor_smul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
    dsimp only [d, F₀]
    simp only [Category.assoc, tensorMap]
    erw [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds
      cylinders symmetricLaws.coherent.gluing
      ((symmetricLaws.fusionDecomposition sectors i j).incl r) (𝟙 (sectors.rep k)) (tm₀ f g) h, Category.id_comp]
    rfl


theorem fiberPure_pathR (s : Finset sectors.Index)
    (hs : ∀ p : symmetricLaws.RightPaths sectors i j k, symmetricLaws.rightLabel sectors i j k p ∈ s) :
    π₀ X.obj (disjointUnion.obj Y.obj V.obj) (sectors.basisTensor cylinders a f)
      (π₀ Y.obj V.obj (sectors.basisTensor cylinders b g) (sectors.basisTensor cylinders c h)) =
      ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, sectors.basisTensor cylinders z
        (symmetricLaws.pathR sectors tensorators i j k a b c m z ≫ tm₀ f (tm₀ g h)) := by
  let d := fun r : Out j k => (symmetricLaws.entryIndex sectors j k r.1 r.2 b c).eval tensorators
  let F₀ : Out j k → (m : sectors.Index) → FiberIndex cylinders sectors m → sectors.extendedHilbert cylinders
    (disjointUnion.obj X.obj (disjointUnion.obj Y.obj V.obj)) :=
    fun r m z =>
    sectors.basisTensor cylinders z (symmetricLaws.tensoratorComponent sectors tensorators i
      (symmetricLaws.outputSector sectors j k r.1) a r.2 m z ≫ tm₀ f ((symmetricLaws.fusionDecomposition
      sectors j k).incl r.1 ≫ tm₀ g h))
  have h₀ (r : Out j k) :
    π₀ X.obj (disjointUnion.obj Y.obj V.obj) (sectors.basisTensor cylinders a f)
      (symmetricLaws.fusionSummandVector sectors g h r) =
    ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, F₀ r m z :=
    symmetricLaws.fiberPure_tensoratorComponents sectors tensorators a r.2 f
      ((symmetricLaws.fusionDecomposition sectors j k).incl r.1 ≫ tm₀ g h) s (fun p => hs ⟨r.1,p⟩)
  trans ∑ r : Out j k, d r • (π₀ X.obj (disjointUnion.obj Y.obj V.obj) (sectors.basisTensor cylinders a f)
    (symmetricLaws.fusionSummandVector sectors g h r))
  · rw [symmetricLaws.fiberPure_basisTensor sectors tensorators b c g h, tensoratorOnBasis]
    simp only [map_sum, map_smul, d]
  trans ∑ m ∈ s, ∑ z : FiberIndex cylinders sectors m, ∑ r : Out j k, d r • F₀ r m z
  · simp_rw [h₀, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_sigma, symmetricLaws.pathR_expand]
    simp only [Preadditive.sum_comp, Linear.smul_comp, sectors.basisTensor_sum, sectors.basisTensor_smul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => ?_
    dsimp only [d, F₀]
    simp only [Category.assoc, tensorMap]
    erw [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds
      cylinders symmetricLaws.coherent.gluing
      (𝟙 (sectors.rep i)) ((symmetricLaws.fusionDecomposition sectors j k).incl r) f (tm₀ g h), Category.id_comp]
    rfl

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
