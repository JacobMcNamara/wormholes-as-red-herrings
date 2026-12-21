module

public import Wormholes.FiberTensor

/-!
# Recovering arbitrary arrows from their simple output components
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
set_option maxHeartbeats 800000

variable {i j l m : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}
  (tensorators : symmetricLaws.TensoratorMatrices sectors)
local notation "Out" => sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
  symmetricLaws.coherent.gluing

/-- Precomposition by any arrow between simple objects keeps generators in
the span of the given coordinates. -/
private theorem precomp_mem (f : sectors.rep i ⟶ X) (V : Submodule ℂ (sectors.extendedHilbert cylinders X.obj))
    (h : ∀ a : FiberIndex cylinders sectors i, sectors.basisTensor cylinders a f ∈ V)
    (z : FiberIndex cylinders sectors m) (g : sectors.rep m ⟶ sectors.rep i) :
    sectors.basisTensor cylinders z (g ≫ f) ∈ V := by
  by_cases he : m = i
  · subst m
    rw [sectors.scalar_same cylinders g, Linear.smul_comp, Category.id_comp, sectors.basisTensor_smul]
    exact V.smul_mem _ (h z)
  · rw [sectors.separate m i he g, Limits.zero_comp, sectors.basisTensor_zero]
    exact V.zero_mem

private theorem expand_middle {V : ProjectorImage bordisms partitionFunction traceFolds} (resolution :
    sectors.Resolution Y)
    (f : X ⟶ Y) (g : Y ⟶ V) :
    (∑ p, (f ≫ resolution.retr p) ≫ resolution.incl p ≫ g) = f ≫ g := by
  conv_rhs => rw [← Category.id_comp g, ← resolution.total_id, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Category.assoc]

theorem fusionSummandVector_mem_of_decomposition (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y)
    (V : Submodule ℂ (sectors.extendedHilbert cylinders (disjointUnion.obj X.obj Y.obj)))
    (h : ∀ r : Out i j, symmetricLaws.fusionSummandVector sectors f g r ∈ V)
      (z : FiberIndex cylinders sectors m) (e : sectors.rep m ⟶ symmetricLaws.pairObj sectors i j) :
    sectors.basisTensor cylinders z (e ≫ symmetricLaws.tensorMap f g) ∈ V := by
  let resolution := symmetricLaws.resolution sectors i j
  have hc : ∑ p, (e ≫ resolution.retr p) ≫ resolution.incl p ≫ symmetricLaws.tensorMap f g = e ≫
    symmetricLaws.tensorMap f g :=
    expand_middle sectors resolution e (symmetricLaws.tensorMap f g)
  erw [← hc, sectors.basisTensor_sum]
  refine V.sum_mem (fun r _ => ?_)
  exact precomp_mem sectors (resolution.incl r ≫ symmetricLaws.tensorMap f g) V (fun a => h ⟨r,a⟩) z (e ≫
    resolution.retr r)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
