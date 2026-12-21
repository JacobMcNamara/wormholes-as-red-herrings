module

public import Wormholes.Composition
public import Wormholes.TracePairingDagger

/-!
# Disjoint union on completed spaces of arrows

`TensorData` records the geometric object and arrow operations together with
closed-manifold Gram multiplicativity, interchange, and dagger compatibility.
No bound on superpositions is an input: Gram multiplicativity proves the
product-norm identity and hence supplies the continuous bilinear extension.
Interchange, dagger compatibility, and pure-tensor inner products then extend
to all completed arrows by density.

This is not yet a monoidal category: object associators, unitors, braiding,
their coherence, and extension to double-commutant multipliers are separate
obligations. No surjectivity of a tensor-product inclusion is asserted.
-/

@[expose] public noncomputable section

namespace Wormholes

private theorem tensor_sum_norm
    {I J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : PositiveKernel I) (L : PositiveKernel J) (v : I → J → H)
    (hgram : ∀ i j k l, inner ℂ (v i j) (v k l) = K.value i k * L.value j l)
    (c : I →₀ ℂ) (d : J →₀ ℂ) :
    ‖c.sum (fun i a => d.sum fun j b => (a * b) • v i j)‖ =
      ‖K.embed c‖ * ‖L.embed d‖ := by
  let z := c.sum fun i a => d.sum fun j b => (a * b) • v i j
  have he : inner ℂ z z = inner ℂ (K.embed c) (K.embed c) *
      inner ℂ (L.embed d) (L.embed d) := by
    rw [K.inner_embed, L.inner_embed]
    unfold z PositiveKernel.pairing
    simp only [Finsupp.sum_inner]
    simp only [Finsupp.inner_sum]
    simp only [Finsupp.sum_mul]
    simp only [Finsupp.mul_sum]
    apply Finsupp.sum_congr
    intro i _
    rw [Finsupp.sum_comm d c]
    apply Finsupp.sum_congr
    intro k _
    apply Finsupp.sum_congr
    intro j _
    apply Finsupp.sum_congr
    intro l _
    simp only [inner_smul_left, inner_smul_right, hgram, RCLike.star_def, map_mul]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
    Real.norm_eq_abs, abs_norm, mul_pow, z] using congrArg norm he

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
  {reflection : ReflectionData Closed Obj}

/-- Disjoint union of spatial manifolds and bordisms. The identities
relate bordisms and their traces before evaluating the partition function ζ. -/
structure TensorData (bordisms : TracePairingData reflection) where
  obj : Obj → Obj → Obj
  pair : {A B C E : Obj} → bordisms.Hom A B → bordisms.Hom C E → bordisms.Hom (obj A C) (obj B E)
  tracePairing_pair : ∀ {A B C E} (f f' : bordisms.Hom A B) (g g' : bordisms.Hom C E),
    bordisms.tracePairing (pair f g) (pair f' g') = bordisms.tracePairing f f' * bordisms.tracePairing g g'
  interchange : ∀ {A B C E F secondTarget} (f' : bordisms.Hom B C) (f : bordisms.Hom A B)
    (g' : bordisms.Hom F secondTarget) (g : bordisms.Hom E F),
    pair (bordisms.comp f' f) (bordisms.comp g' g) = bordisms.comp (pair f' g') (pair f g)
  dagger : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E),
    bordisms.dag (pair f g) = pair (bordisms.dag f) (bordisms.dag g)

namespace TensorData

variable [TopologicalSpace Closed] {bordisms : TracePairingData reflection} (disjointUnion : bordisms.TensorData)
  (partitionFunction : PartitionFunction reflection) {A B C E F secondTarget : Obj}

/-- Gram multiplicativity gives an exact norm product for arbitrary finite
superpositions of disjoint arrows. -/
theorem tensor_sum_norm (c : bordisms.Hom A B →₀ ℂ) (d : bordisms.Hom C E →₀ ℂ) :
    ‖c.sum (fun f a => d.sum fun g b => (a * b) • bordisms.ket partitionFunction (disjointUnion.pair f g))‖ =
      ‖(bordisms.homKernel partitionFunction A B).embed c‖ * ‖(bordisms.homKernel partitionFunction C E).embed
        d‖ := by
  apply Wormholes.tensor_sum_norm (bordisms.homKernel partitionFunction A B)
    (bordisms.homKernel partitionFunction C E)
  intro f g f' g'
  rw [bordisms.overlap, disjointUnion.tracePairing_pair, map_mul, bordisms.homKernel_value,
    bordisms.homKernel_value]

/-- Existence of the bilinear extension follows from the proved norm
identity, using the same extension theorem as for completed composition. -/
theorem exists_tensor (A B C E : Obj) :
    ∃ T : bordisms.HSHom partitionFunction A B →L[ℂ] bordisms.HSHom partitionFunction C E →L[ℂ]
        bordisms.HSHom partitionFunction (disjointUnion.obj A C) (disjointUnion.obj B E),
      (∀ f g, T (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g) =
        bordisms.ket partitionFunction (disjointUnion.pair f g)) ∧ ‖T‖ ≤ 1 := by
  apply PositiveKernel.exists_bilinear_extension (bordisms.homKernel partitionFunction A B)
    (bordisms.homKernel partitionFunction C E) (fun f g => bordisms.ket partitionFunction (disjointUnion.pair
      f g))
  intro c d
  exact (disjointUnion.tensor_sum_norm partitionFunction c d).le

/-- Disjoint union of arbitrary completed arrows. -/
def tensor (A B C E : Obj) : bordisms.HSHom partitionFunction A B →L[ℂ] bordisms.HSHom partitionFunction C
    E →L[ℂ]
    bordisms.HSHom partitionFunction (disjointUnion.obj A C) (disjointUnion.obj B E) :=
  (disjointUnion.exists_tensor partitionFunction A B C E).choose

@[simp]
theorem tensor_ket (f : bordisms.Hom A B) (g : bordisms.Hom C E) :
    disjointUnion.tensor partitionFunction A B C E (bordisms.ket partitionFunction f)
      (bordisms.ket partitionFunction g) = bordisms.ket partitionFunction (disjointUnion.pair f g) :=
  (disjointUnion.exists_tensor partitionFunction A B C E).choose_spec.1 f g

theorem tensor_norm_le (A B C E : Obj) : ‖disjointUnion.tensor partitionFunction A B C E‖ ≤ 1 :=
  (disjointUnion.exists_tensor partitionFunction A B C E).choose_spec.2

/-- The dense label values uniquely determine the continuous bilinear map. -/
theorem tensor_unique
    (T : bordisms.HSHom partitionFunction A B →L[ℂ] bordisms.HSHom partitionFunction C E →L[ℂ]
      bordisms.HSHom partitionFunction (disjointUnion.obj A C) (disjointUnion.obj B E))
    (h : ∀ f g, T (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g) =
      bordisms.ket partitionFunction (disjointUnion.pair f g)) :
    T = disjointUnion.tensor partitionFunction A B C E := by
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction A B).dense_span_ket
  rintro _ ⟨f, rfl⟩
  apply ContinuousLinearMap.ext_on (bordisms.homKernel partitionFunction C E).dense_span_ket
  rintro _ ⟨g, rfl⟩
  exact (h f g).trans (disjointUnion.tensor_ket partitionFunction f g).symm

/-- Inner products of pure completed tensors factor exactly. -/
theorem tensor_inner (f f' : bordisms.HSHom partitionFunction A B) (g g' : bordisms.HSHom partitionFunction
    C E) :
    inner ℂ (disjointUnion.tensor partitionFunction A B C E f g) (disjointUnion.tensor partitionFunction A
      B C E f' g') =
      inner ℂ f f' * inner ℂ g g' := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, inner_add_left, hx, hy, add_mul]
  | hsmul a x hx =>
    simp only [map_smul, smul_apply, inner_smul_left, hx, mul_assoc]
  | hket f =>
    induction f' using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, inner_add_right, hx, hy, add_mul]
    | hsmul a x hx =>
      simp only [map_smul, smul_apply, inner_smul_right, hx, mul_assoc]
    | hket f' =>
      induction g using (bordisms.homKernel partitionFunction C E).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, inner_add_left, hx, hy, mul_add]
      | hsmul a x hx =>
        simp only [map_smul, inner_smul_left, hx, mul_left_comm]
      | hket g =>
        induction g' using (bordisms.homKernel partitionFunction C E).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd x y hx hy => simp only [map_add, inner_add_right, hx, hy, mul_add]
        | hsmul a x hx =>
          simp only [map_smul, inner_smul_right, hx, mul_left_comm]
        | hket g' =>
          rw [tensor_ket, tensor_ket, bordisms.overlap, disjointUnion.tracePairing_pair, map_mul,
            bordisms.overlap, bordisms.overlap]

/-- The completed disjoint-union product has the expected cross norm. -/
theorem tensor_norm (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction C E) :
    ‖disjointUnion.tensor partitionFunction A B C E f g‖ = ‖f‖ * ‖g‖ := by
  have h := disjointUnion.tensor_inner partitionFunction f f g g
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
    Real.norm_eq_abs, abs_norm, mul_pow] using congrArg norm h

/-- Dagger compatibility extends from bordisms to all
completed arrows. -/
theorem tensor_dagger (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction C E) :
    bordisms.dagger partitionFunction (disjointUnion.tensor partitionFunction A B C E f g) =
      disjointUnion.tensor partitionFunction B A E C (bordisms.dagger partitionFunction f)
        (bordisms.dagger partitionFunction g) := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, map_smulₛₗ, hx]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction C E).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul a x hx => simp only [map_smul, map_smulₛₗ, hx]
    | hket g => rw [tensor_ket, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.dagger_ket, tensor_ket,
        disjointUnion.dagger]

variable (traceFolds : bordisms.TraceFolds)

/-- The geometric interchange law extends to arbitrary completed arrows. -/
theorem tensor_interchange
    (f' : bordisms.HSHom partitionFunction B C) (f : bordisms.HSHom partitionFunction A B)
    (g' : bordisms.HSHom partitionFunction F secondTarget) (g : bordisms.HSHom partitionFunction E F) :
    disjointUnion.tensor partitionFunction A C E secondTarget (compose partitionFunction traceFolds A B C f' f)
      (compose partitionFunction traceFolds E F secondTarget g' g) =
      compose partitionFunction traceFolds (disjointUnion.obj A E) (disjointUnion.obj B F)
        (disjointUnion.obj C secondTarget)
        (disjointUnion.tensor partitionFunction B C F secondTarget f' g') (disjointUnion.tensor partitionFunction A B
          E F f g) := by
  induction f' using (bordisms.homKernel partitionFunction B C).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
  | hsmul a x hx => simp only [map_smul, smul_apply, hx]
  | hket f' =>
    induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
    | hsmul a x hx => simp only [map_smul, smul_apply, hx]
    | hket f =>
      induction g' using (bordisms.homKernel partitionFunction F secondTarget).induction_ket with
      | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
      | hzero => simp
      | hadd x y hx hy => simp only [map_add, add_apply, hx, hy]
      | hsmul a x hx => simp only [map_smul, smul_apply, hx]
      | hket g' =>
        induction g using (bordisms.homKernel partitionFunction E F).induction_ket with
        | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
        | hzero => simp
        | hadd x y hx hy => simp only [map_add, hx, hy]
        | hsmul a x hx => simp only [map_smul, hx]
        | hket g =>
          rw [compose_ket, compose_ket, tensor_ket, tensor_ket, tensor_ket,
            compose_ket, disjointUnion.interchange]

end TensorData
end TracePairingData
end Wormholes
