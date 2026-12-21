module

public import Wormholes.MorphismDiagrams
public import Wormholes.GramTensor

/-!
# Amplification of arrow diagrams

Tensor every diagram with the identity of a represented spectator and
amplify its matrix by a matching identity matrix. The new hom spaces are
the exact linear images of the original diagram spaces.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}

namespace MorphismDiagrams

variable {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {E : ι → Type*}
  [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}

/-- The linear map that tensors an arrow pair with an identity spectator. -/
def amplifyMap (symmetricLaws : boundaryOps.SymmetricLaws) (V : ProjectorImage bordisms partitionFunction
    traceFolds)
    (B : Type*) [Fintype B] (i j : ι) :
    MatrixMorphismPair (X j) (X i) (E j) (E i) →ₗ[ℂ]
      MatrixMorphismPair (symmetricLaws.prod (X j) V) (symmetricLaws.prod (X i) V) (E j × B) (E i × B) where
  toFun p := (p.1 ⊗ₖ (1 : Matrix B B ℂ), symmetricLaws.tensorMap p.2 (𝟙 V))
  map_add' p q := by
    apply Prod.ext
    · exact Matrix.add_kronecker _ _ _
    · exact symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_add_left partitionFunction traceFolds
        cylinders symmetricLaws.coherent.gluing _ _ _
  map_smul' c p := by
    apply Prod.ext
    · exact Matrix.smul_kronecker _ _ _
    · exact symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_smul_left partitionFunction traceFolds
        cylinders symmetricLaws.coherent.gluing _ _ _

omit [∀ i, Fintype (E i)] in
@[simp] theorem amplifyMap_apply (symmetricLaws : boundaryOps.SymmetricLaws) (V : ProjectorImage bordisms partitionFunction traceFolds)
    (B : Type*) [Fintype B] (i j : ι) (p : MatrixMorphismPair (X j) (X i) (E j) (E i)) :
    amplifyMap symmetricLaws V B i j p = (p.1 ⊗ₖ (1 : Matrix B B ℂ), symmetricLaws.tensorMap p.2 (𝟙 V)) := rfl

variable (diagrams : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws)
  {V : ProjectorImage bordisms partitionFunction traceFolds} (v : V.HSProjector) (B : Type*) [Fintype B]
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

/-- Amplify every diagram by a spectator with the matching identity trace. -/
def amplify : MorphismDiagrams (fun i => symmetricLaws.prod (X i) V) (fun i => E i × B)
    (fun i => symmetricLaws.prodHSProjector (x i) v) where
  hom i j := (diagrams.hom i j).map (amplifyMap symmetricLaws V B i j)
  identity i := by
    refine ⟨(1, 𝟙 (X i)), diagrams.identity i, ?_⟩
    apply Prod.ext
    · apply Matrix.ext
      rintro ⟨a, b⟩ ⟨c, d⟩
      by_cases hac : a = c <;> by_cases hbd : b = d <;>
        simp [amplifyMap, Matrix.one_apply, hac, hbd]
    · rfl
  dagger := by
    intro i j a ha
    obtain ⟨p, hp, rfl⟩ := ha
    refine ⟨(p.1ᴴ, imageDagger partitionFunction traceFolds p.2), diagrams.dagger p hp, ?_⟩
    apply Prod.ext
    · change p.1ᴴ ⊗ₖ (1 : Matrix B B ℂ) = (p.1 ⊗ₖ (1 : Matrix B B ℂ))ᴴ
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    · change symmetricLaws.tensorMap (imageDagger partitionFunction traceFolds p.2) (𝟙 V) =
        imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap p.2 (𝟙 V))
      simp only [BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.dagger_tensorHom,
        imageDagger_id]
  comp := by
    intro i j k a b ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    refine ⟨(p.1 * q.1, q.2 ≫ p.2), diagrams.comp p q hp hq, ?_⟩
    apply Prod.ext
    · change (p.1 * q.1) ⊗ₖ (1 : Matrix B B ℂ) =
        (p.1 ⊗ₖ (1 : Matrix B B ℂ)) * (q.1 ⊗ₖ (1 : Matrix B B ℂ))
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    · change symmetricLaws.tensorMap (q.2 ≫ p.2) (𝟙 V) =
        symmetricLaws.tensorMap q.2 (𝟙 V) ≫ symmetricLaws.tensorMap p.2 (𝟙 V)
      simpa only [Category.id_comp] using
        symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp partitionFunction traceFolds cylinders
          symmetricLaws.coherent.gluing q.2 (𝟙 V) p.2 (𝟙 V)
  gram := by
    intro i j a ha b hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨q, hq, rfl⟩ := hb
    change ((p.1 ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (q.1 ⊗ₖ (1 : Matrix B B ℂ))).trace =
      inner ℂ ((symmetricLaws.prodHSProjector (x j) v).outKet (symmetricLaws.tensorMap p.2 (𝟙 V)))
        ((symmetricLaws.prodHSProjector (x j) v).outKet (symmetricLaws.tensorMap q.2 (𝟙 V)))
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one,
      diagrams.gram i j p hp q hq, symmetricLaws.outKet_tensor, symmetricLaws.outKet_tensor,
        v.outKet_id cylinders]
    exact ((disjointUnion.tensor_inner partitionFunction ((x j).outKet p.2) ((x j).outKet q.2) v.ket v.ket).trans
      (congrArg (inner ℂ ((x j).outKet p.2) ((x j).outKet q.2) * ·) hv)).symm

/-- Membership in an amplified hom space is precisely the stated image. -/
theorem amplify_mem_iff (i j : ι)
    (a : MatrixMorphismPair (symmetricLaws.prod (X j) V) (symmetricLaws.prod (X i) V) (E j × B) (E i × B)) :
    a ∈ (diagrams.amplify symmetricLaws v B hv).hom i j ↔
      ∃ p ∈ diagrams.hom i j, (p.1 ⊗ₖ (1 : Matrix B B ℂ), symmetricLaws.tensorMap p.2 (𝟙 V)) = a := by
  rfl

end MorphismDiagrams
end Wormholes.TracePairingData
