module

public import Wormholes.EuclideanEvolution
public import Wormholes.KernelExtension
public import Wormholes.CompactFromKet

/-!
# From kets to compact operators

For N : A → B the ket of N in ℋ̃_B ⊗ ℋ̃_{Ā} determines the matrix
coefficients of N̂. We use the inner products of these kets and the
matrix coefficient identity to bound the operator norm by the norm for
the trace pairing. Thus N ↦ N̂ extends to the completion of the space of
linear combinations of bordisms modulo null vectors. Every operator in
the image is compact.
-/

@[expose] public noncomputable section

open InnerProductSpace

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders) (A B : Obj)

/-- For a QFT take `Hbar` = ℋ̃_{Ā}, `conj` = 𝒯̂_A and `E` = ℋ̃_{B ⊔ Ā}
with its pure tensors from (4.9). Here we use just the displayed identities
for inner products and matrix coefficients. The norm bound follows below. -/
structure HomKetData where
  Hbar : Type hb
  [normedHbar : NormedAddCommGroup Hbar]
  [innerHbar : InnerProductSpace ℂ Hbar]
  ketSpace : Type e
  [normedE : NormedAddCommGroup ketSpace]
  [innerE : InnerProductSpace ℂ ketSpace]
  [completeE : CompleteSpace ketSpace]
  pure : evolution.stateSpace B → Hbar → ketSpace
  pure_inner : ∀ u v y z,
    inner ℂ (pure u v) (pure y z) = inner ℂ u y * inner ℂ v z
  pure_dense : (Submodule.span ℂ {pure u v | (u : evolution.stateSpace B) (v : Hbar)}).topologicalClosure = ⊤
  conj : evolution.stateSpace A ≃ₗᵢ⋆[ℂ] Hbar
  ket : bordisms.Hom A B → ketSpace
  ket_inner : ∀ f g, inner ℂ (ket f) (ket g) = partitionFunction.ζ (bordisms.tracePairing f g)
  matrix_coeff : ∀ f x y, inner ℂ y (evolution.op f x) = inner ℂ (pure y (conj x)) (ket f)

attribute [instance] HomKetData.normedHbar HomKetData.innerHbar
  HomKetData.normedE HomKetData.innerE HomKetData.completeE

namespace HomKetData

variable {evolution A B} (P : HomKetData.{h,hb,e} evolution A B)

/-- The canonical isometric realization of a completed bordism hom space as kets. -/
def ketEmbedding : bordisms.HSHom partitionFunction A B →ₗᵢ[ℂ] P.ketSpace :=
  realizationEmbedding (bordisms.homKernel partitionFunction A B) P.ket (fun f g => by
    rw [bordisms.homKernel_value]
    exact P.ket_inner f g)

@[simp]
theorem ketEmbedding_ket (f : bordisms.Hom A B) : P.ketEmbedding (bordisms.ket partitionFunction f) = P.ket f :=
  realizationEmbedding_ket _ _ _ f

/-- The operator ∑ᵢ cᵢ N̂ᵢ for a finite linear combination ∑ᵢ cᵢ Nᵢ. -/
def formalAction (_P : HomKetData.{h,hb,e} evolution A B) :
    (bordisms.Hom A B →₀ ℂ) →ₗ[ℂ] (evolution.stateSpace A →L[ℂ] evolution.stateSpace B) :=
  Finsupp.linearCombination ℂ evolution.op

theorem formalAction_matrix_coeff (c : bordisms.Hom A B →₀ ℂ) (x : evolution.stateSpace A)
    (y : evolution.stateSpace B) :
    inner ℂ y (P.formalAction c x) =
      inner ℂ (P.pure y (P.conj x)) (P.ketEmbedding ((bordisms.homKernel partitionFunction A B).embed c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp [hc, hd]
  | single f a =>
    simp [formalAction, PositiveKernel.embed_single, P.ketEmbedding_ket, P.matrix_coeff]

/-- The operator norm of a superposition is at most its universal Hilbert norm.
This follows from the formula for matrix coefficients in terms of kets. -/
theorem formalAction_bound (c : bordisms.Hom A B →₀ ℂ) :
    ‖P.formalAction c‖ ≤ ‖(bordisms.homKernel partitionFunction A B).embed c‖ := by
  have h := opNorm_sub_le_tensorKet_sub P.pure P.pure_inner P.conj (P.formalAction c) 0
    (P.ketEmbedding ((bordisms.homKernel partitionFunction A B).embed c)) 0
    (P.formalAction_matrix_coeff c) (by intros; simp)
  simpa using h

private theorem dense_embed : DenseRange (bordisms.homKernel partitionFunction A B).embed := by
  change Dense (LinearMap.range (bordisms.homKernel partitionFunction A B).embed :
    Set (bordisms.HSHom partitionFunction A B))
  rw [PositiveKernel.range_embed]
  exact (bordisms.homKernel partitionFunction A B).dense_span_ket

/-- The continuous extension of N ↦ N̂ to the Hilbert space of morphisms. -/
def action : bordisms.HSHom partitionFunction A B →L[ℂ] (evolution.stateSpace A →L[ℂ] evolution.stateSpace B) :=
  P.formalAction.extendOfNorm (bordisms.homKernel partitionFunction A B).embed

theorem action_embed (c : bordisms.Hom A B →₀ ℂ) :
    P.action ((bordisms.homKernel partitionFunction A B).embed c) = P.formalAction c := by
  apply LinearMap.extendOfNorm_eq (dense_embed (bordisms := bordisms) (partitionFunction := partitionFunction)
    (A := A) (B := B))
  exact ⟨1, fun c => by simpa using P.formalAction_bound c⟩

@[simp]
theorem action_ket (f : bordisms.Hom A B) : P.action (bordisms.ket partitionFunction f) = evolution.op f := by
  have h := P.action_embed (Finsupp.single f 1)
  simpa [PositiveKernel.embed_single, formalAction] using h

/-- The operator norm is bounded by the norm for the trace pairing. -/
theorem action_norm_le_one : ‖P.action‖ ≤ 1 := by
  apply LinearMap.opNorm_extendOfNorm_le
    (dense_embed (bordisms := bordisms) (partitionFunction := partitionFunction) (A := A) (B := B)) (by norm_num)
  intro c
  simpa using P.formalAction_bound c

/-- The matrix coefficient identity extends by continuity. -/
theorem action_matrix_coeff (t : bordisms.HSHom partitionFunction A B) (x : evolution.stateSpace A)
    (y : evolution.stateSpace B) :
    inner ℂ y (P.action t x) = inner ℂ (P.pure y (P.conj x)) (P.ketEmbedding t) := by
  have heq : (fun t : bordisms.HSHom partitionFunction A B => inner ℂ y (P.action t x)) =
      (fun t : bordisms.HSHom partitionFunction A B => inner ℂ (P.pure y (P.conj x)) (P.ketEmbedding t)) := by
    apply (dense_embed (bordisms := bordisms) (partitionFunction := partitionFunction) (A := A)
      (B := B)).equalizer
      (by fun_prop) (by fun_prop)
    funext c
    simp only [Function.comp_apply, P.action_embed]
    exact P.formalAction_matrix_coeff c x y
  exact congrFun heq t

/-- The operator corresponding to any ket in the image is compact. -/
theorem action_compact (t : bordisms.HSHom partitionFunction A B) : IsCompactOperator (P.action t) :=
  isCompactOperator_of_tensorKet P.pure P.pure_inner P.pure_dense P.conj
    (P.action t) (P.ketEmbedding t) (P.action_matrix_coeff t)

/-- Agreement on bordisms determines the continuous linear extension. -/
theorem action_unique (T : bordisms.HSHom partitionFunction A B →L[ℂ]
    (evolution.stateSpace A →L[ℂ] evolution.stateSpace B))
    (hT : ∀ f, T (bordisms.ket partitionFunction f) = evolution.op f) : T = P.action := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A B).dense_span_ket
  rintro _ ⟨f, rfl⟩
  exact (hT f).trans (P.action_ket f).symm

end HomKetData
end Wormholes.TracePairingData.EuclideanEvolution
