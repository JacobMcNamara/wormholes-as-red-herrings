module

public import Wormholes.TwinLink

/-!
# Morphisms to and between objects of the form X ⊔ V̄

For morphisms Xⱼ → Xᵢ ⊔ V̄ use the adjoint of the identification
by Frobenius reciprocity. For morphisms Xⱼ ⊔ V̄ → Xᵢ ⊔ V̄ use
partial transpose in V, with the statistics sign in the matrix
formula.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory
open scoped Classical

open Matrix


universe u


open scoped Kronecker

namespace MorphismDiagrams

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  {V : ProjectorImage bordisms partitionFunction traceFolds}
  (diagrams : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector)
    (B : Type u) [Fintype B]


variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B) (e : ℂ)

set_option maxHeartbeats 2000000

namespace TwinPrefix

variable {A e} (D : TwinPrefix A e)
  (h : CrossingLaws symmetricLaws v e)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

abbrev family := (D.link h hv).join cylinders hi T T'

theorem reverse_mem (i j : ι)
    (p : MatrixMorphismPair (X j) (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)) (E j) (E i × B)) :
    p ∈ (D.family h hv hi T T').hom (.inr i) (.inl j) ↔
      ∃ q ∈ A.leading.hom j i, ((matrixDualizeFirstOutput (E i) (E j) B q.1)ᴴ,
        imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput (x j) v (x i) q.2)) = p := by
  constructor
  · intro hp
    have hq := (D.family h hv hi T T').dagger (i := .inr i) (j := .inl j) p hp
    unfold family at hq
    rw [Link.join_maps_eq] at hq
    obtain ⟨q,hq',he⟩ := hq
    refine ⟨q,hq',?_⟩
    have hm : matrixDualizeFirstOutput (E i) (E j) B q.1 = p.1ᴴ := congrArg Prod.fst he
    have hf : symmetricLaws.dualizeFirstOutput (x j) v (x i) q.2 = imageDagger partitionFunction traceFolds
      p.2 := congrArg Prod.snd he
    rw [hm, hf, Matrix.conjTranspose_conjTranspose, imageDagger_invol]
  · rintro ⟨q,hq,rfl⟩
    apply (D.family h hv hi T T').dagger (i := .inl j) (j := .inr i)
      (matrixDualizeFirstOutput (E i) (E j) B q.1, symmetricLaws.dualizeFirstOutput (x j) v (x i) q.2)
    unfold family
    rw [Link.join_maps_eq]
    exact ⟨q,hq,rfl⟩

theorem partialTranspose_mem (i j : ι)
    (p : MatrixMorphismPair (symmetricLaws.prod (X j) (symmetricLaws.dualObj v)) (symmetricLaws.prod (X i)
      (symmetricLaws.dualObj v))
      (E j × B) (E i × B)) :
    p ∈ (D.family h hv hi T T').hom (.inr i) (.inr j) ↔
      ∃ q ∈ A.slice.hom i j, (e • matrixPartialTranspose (E j) (E i) B q.1,
        symmetricLaws.partialTranspose (x j) (x i) v q.2) = p := by
  unfold family
  rw [D.join_partialTranspose]
  rfl

end TwinPrefix
end MorphismDiagrams
end Wormholes.TracePairingData
