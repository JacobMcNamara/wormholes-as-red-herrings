module

public import Wormholes.BUEntries
public import Wormholes.VonNeumannNorm
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Embedding the regular double commutant into its Hilbert sums

The regular Hilbert spaces of a one-term sum have one coordinate.  Inserting
an operator and taking its only matrix entry are inverse operations.  The
inclusion also preserves adjoints and the uniform operator norm.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBUvN bordisms partitionFunction traceFolds}

abbrev singleton (X : CBUvN bordisms partitionFunction traceFolds) : BUSum.{w} bordisms partitionFunction
    traceFolds where
  Index := PUnit.{w+1}
  summand _ := X.obj

def original (f : X ⟶ Y) : vNHom partitionFunction traceFolds X.obj Y.obj := f

def amplify (f : X ⟶ Y) : singleton.{w} X ⟶ singleton.{w} Y :=
  mkHom (M := ‖original f‖)
    (fun A => lpMap (fun _ : PUnit.{w+1} => f.val A)
      ⟨‖f.val A‖, fun _ => le_rfl⟩)
    (fun A => lpMap_norm_le _ _ (norm_nonneg _) (fun _ => vN_norm_apply_le partitionFunction traceFolds f A))
    (by
      intro A B U h x
      apply lp.ext
      funext i
      exact f.property.2 U h (x i))

@[simp] theorem amplify_apply (f : X ⟶ Y) (A : Obj) (x : (singleton.{w} X).overlapSpace A)
    (i : (singleton.{w} X).Index) : (amplify.{w} f).val A x i = f.val A (x i) := rfl

def compress (f : singleton.{w} X ⟶ singleton.{w} Y) : X ⟶ Y :=
  entry f PUnit.unit PUnit.unit

@[simp] theorem compress_amplify (f : X ⟶ Y) : compress (amplify.{w} f) = f := by
  apply Subtype.ext
  funext A
  apply ContinuousLinearMap.ext
  intro x
  let : DecidableEq (singleton.{w} X).Index := fun a b => Classical.propDecidable (a = b)
  unfold compress
  rw [entry_apply, amplify_apply, lp.single_apply_self]

@[simp] theorem amplify_compress (f : singleton.{w} X ⟶ singleton.{w} Y) :
    amplify (compress f) = f := by
  apply entry_ext
  intro i j
  cases i
  cases j
  exact compress_amplify (compress f)

def embedding : CBUvN bordisms partitionFunction traceFolds ⥤ BUSum.{w} bordisms partitionFunction
    traceFolds where
  obj := singleton
  map f := amplify f
  map_id T := arrow_ext (by intro A x; apply lp.ext; rfl)
  map_comp f g := arrow_ext (by intro A x; apply lp.ext; rfl)

instance embedding_faithful :
    (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).Faithful where
  map_injective {X Y} f g h := by
    change amplify.{w} f = amplify.{w} g at h
    simpa only [compress_amplify] using congrArg compress h

instance embedding_full :
    (embedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).Full where
  map_surjective f := ⟨compress f, amplify_compress f⟩

@[simp] theorem embedding_dagger (f : X ⟶ Y) :
    embedding.{w}.map (vNDagger partitionFunction traceFolds f) = dagger (embedding.{w}.map f) := by
  apply arrow_ext
  intro A x
  change lpMap (fun _ : PUnit.{w+1} => (f.val A).adjoint)
      ⟨‖(f.val A).adjoint‖, fun _ => le_rfl⟩ x =
    (lpMap (fun _ : PUnit.{w+1} => f.val A) ⟨‖f.val A‖, fun _ => le_rfl⟩).adjoint x
  rw [lpMap_adjoint]

@[simp] theorem amplify_norm (f : X ⟶ Y) :
    ‖amplify.{w} f‖ = ‖original f‖ := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (f := (show lp
      (fun A => (singleton.{w} X).overlapSpace A →L[ℂ] (singleton.{w} Y).overlapSpace A)
      (⊤ : ENNReal) from (amplify.{w} f).val)) (norm_nonneg _)
    intro A
    exact lpMap_norm_le (fun _ : PUnit.{w+1} => f.val A) ⟨‖f.val A‖, fun _ => le_rfl⟩ (norm_nonneg _)
      (fun _ => vN_norm_apply_le partitionFunction traceFolds f A)
  · apply vN_norm_le partitionFunction traceFolds
    intro A
    have b := matrix_norm_le (amplify.{w} f).val PUnit.unit PUnit.unit A
    change ‖(compress (amplify.{w} f)).val A‖ ≤ ‖amplify.{w} f‖ at b
    rw [compress_amplify] at b
    exact b

end Wormholes.TracePairingData.BUSum
