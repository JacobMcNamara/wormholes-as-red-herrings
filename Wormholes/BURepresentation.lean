module

public import Wormholes.BUCornerNorm
public import Wormholes.BUEmbedding

/-!
# The concrete representation of the projection completion

The image of each corner hom space consists exactly of bounded operator
families satisfying its matrix coefficient equations. This characterization
can be applied to a family reconstructed from a functional on the predual.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- The original objects embed as one-term sums with identity support. -/
def embedding : CBUvN bordisms partitionFunction traceFolds ⥤ CBU.{w} bordisms partitionFunction traceFolds :=
  BUSum.embedding ⋙ inclusion

instance embedding_full :
    (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).Full := by
  unfold embedding
  infer_instance

instance embedding_faithful :
    (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).Faithful := by
  unfold embedding
  infer_instance

@[simp] theorem embedding_dagger {A B : CBUvN bordisms partitionFunction traceFolds} (f : A ⟶ B) :
    embedding.{w}.map (vNDagger partitionFunction traceFolds f) = dagger (embedding.{w}.map f) := by
  simp only [embedding, Functor.comp_map, BUSum.embedding_dagger, inclusion_dagger]

@[simp] theorem embedding_norm {A B : CBUvN bordisms partitionFunction traceFolds} (f : A ⟶ B) :
    ‖embedding.{w}.map f‖ = ‖BUSum.original f‖ := BUSum.amplify_norm.{w} f

/-- The regular matrix representation, retaining every auxiliary boundary. -/
def represent (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗᵢ[ℂ] BUSum.Family X.ambient Y.ambient where
  toFun f := f.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

abbrev matrices (X Y : CBU.{w} bordisms partitionFunction traceFolds) :=
  LinearMap.range (represent X Y).toLinearMap

def matrixEquiv (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] matrices X Y := (represent X Y).equivRange

@[simp] theorem represent_apply (f : X ⟶ Y) (A : Obj) (x : X.ambient.overlapSpace A) :
    represent X Y f A x = f.val.val A x := rfl

set_option maxHeartbeats 750000 in
/-- Equality of matrix coefficients on the represented space is sufficient
to recognize membership. Here all the vectors are in the ambient spaces,
including vectors outside the support of the respective projection. -/
theorem mem_matrices_of_coefficients
    (T : BUSum.Family X.ambient Y.ambient)
    (h : ∀ (A B : Obj) (x : X.ambient.overlapSpace A) (y : Y.ambient.overlapSpace A)
        (z : X.ambient.overlapSpace B) (v : Y.ambient.overlapSpace B),
      (∀ f : X ⟶ Y, inner ℂ y (f.val.val A x) = inner ℂ v (f.val.val B z)) →
      inner ℂ y (T A x) = inner ℂ v (T B z)) :
    T ∈ matrices X Y := by
  have hT : T ∈ BUSum.arrows X.ambient Y.ambient := by
    intro A B U hu x
    apply ext_inner_left ℂ
    intro y
    rw [← (Y.ambient.right U hu).adjoint_inner_left]
    apply h
    intro f
    rw [(Y.ambient.right U hu).adjoint_inner_left, f.val.property A B U hu x]
  let F : X.ambient ⟶ Y.ambient := ⟨T, hT⟩
  have hs : X.projector ≫ F = F := by
    apply BUSum.arrow_ext
    intro A x
    apply ext_inner_left ℂ
    intro y
    exact h A A (X.projector.val A x) y x y fun f =>
      congrArg (fun g : X.ambient ⟶ Y.ambient => inner ℂ y (g.val A x)) f.property.1
  have ht : F ≫ Y.projector = F := by
    apply BUSum.arrow_ext
    intro A x
    apply ext_inner_left ℂ
    intro y
    rw [BUSum.comp_apply, ← (Y.projector.val A).adjoint_inner_left]
    apply h A A x _ x y
    intro f
    rw [(Y.projector.val A).adjoint_inner_left]
    exact congrArg (fun g : X.ambient ⟶ Y.ambient => inner ℂ y (g.val A x)) f.property.2
  exact ⟨⟨F, hs, ht⟩, rfl⟩

end Wormholes.TracePairingData.CBU
