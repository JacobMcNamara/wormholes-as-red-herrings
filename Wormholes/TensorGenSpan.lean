module

public import Wormholes.ProductSpan
public import Wormholes.TensoratorOrthogonal

/-!
# The tensorator rows generate every boundary product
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

private theorem recover_row {E α β δ : Type*} [AddCommGroup E] [Module ℂ E]
    [Fintype α] [Fintype β] [Fintype δ] [DecidableEq δ]
    (v : δ → E) (c : α → β → δ → ℂ) (r : δ)
    (h : ∀ s, (∑ a, ∑ b, star (c a b r) * c a b s) = if r = s then (1 : ℂ) else 0) :
    (∑ a, ∑ b, star (c a b r) • (∑ s, c a b s • v s)) = v r := by
  simp only [Finset.smul_sum, smul_smul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset β)) (t := (Finset.univ : Finset δ))]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h]
  simp

theorem fusionSummandVector_mem (f : sectors.rep i ⟶ X) (g : sectors.rep j ⟶ Y)
    (V : Submodule ℂ (sectors.extendedHilbert cylinders (disjointUnion.obj X.obj Y.obj)))
    (h : ∀ a b, symmetricLaws.tensoratorOnBasis sectors tensorators a b f g ∈ V) (r : Out i j) :
    symmetricLaws.fusionSummandVector sectors f g r ∈ V := by
  have hv := recover_row (symmetricLaws.fusionSummandVector sectors f g)
    (fun a b (s : Out i j) => (symmetricLaws.entryIndex sectors i j s.1 s.2 a b).eval tensorators) r
      (symmetricLaws.entry_rows sectors tensorators i j r)
  rw [← hv]
  exact V.sum_mem fun a _ => V.sum_mem fun b _ => V.smul_mem _ (h a b)

theorem tensorBasic_span (A B : Obj) (V : Submodule ℂ (sectors.extendedHilbert cylinders (disjointUnion.obj
    A B)))
    (hc : IsClosed (V : Set (sectors.extendedHilbert cylinders (disjointUnion.obj A B))))
    (h : ∀ x y, symmetricLaws.tensorBasic sectors tensorators A B x y ∈ V) : V = ⊤ := by
  have hin : Submodule.span ℂ (Set.range (sectors.basic cylinders (disjointUnion.obj A B))) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m,z,f⟩,rfl⟩
    apply symmetricLaws.basisTensor_mem_of_rows sectors A B V hc _ z f
    intro i j a b r
    exact symmetricLaws.fusionSummandVector_mem sectors tensorators a b V (fun c d => h ⟨i,c,a⟩ ⟨j,d,b⟩) r
  apply top_unique
  rw [← sectors.basic_dense cylinders (disjointUnion.obj A B)]
  exact Submodule.topologicalClosure_minimal _ hin hc

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
