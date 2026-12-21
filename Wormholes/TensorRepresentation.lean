module

public import Wormholes.HomRealization
public import Wormholes.TensorArrows

/-!
# Hilbert space factorization under disjoint union

For Hilbert spaces and Euclidean evolution operators as in Definition 4.6,
`Factorization` gives the bilinear pure tensor maps of (4.9). The inner
product formula and density of their linear span express unitarity of
the induced maps on completed tensor products.

Naturality for pairs of bordisms extends to pairs of morphisms in the
Hilbert space completion by density. This argument still applies when
the inclusion ℋ_B → ℋ̃_B is not surjective.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}

/-- Pure tensor maps for (4.9), natural in bordisms. The equations for the
associator, unitors and symmetry are imposed separately. -/
structure Factorization (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (disjointUnion : bordisms.TensorData) where
  pure : ∀ A B, evolution.stateSpace A →L[ℂ] evolution.stateSpace B →L[ℂ] evolution.stateSpace
    (disjointUnion.obj A B)
  pure_inner : ∀ A B (x x' : evolution.stateSpace A) (y y' : evolution.stateSpace B),
    inner ℂ (pure A B x y) (pure A B x' y') = inner ℂ x x' * inner ℂ y y'
  pure_dense : ∀ A B,
    (Submodule.span ℂ {pure A B x y | (x : evolution.stateSpace A)
      (y : evolution.stateSpace B)}).topologicalClosure = ⊤
  naturality : ∀ {A B C E} (f : bordisms.Hom A B) (g : bordisms.Hom C E)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C),
    evolution.op (disjointUnion.pair f g) (pure A C x y) = pure B E (evolution.op f x) (evolution.op g y)

namespace Factorization

variable {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {disjointUnion :
  bordisms.TensorData}
  (V : Factorization evolution disjointUnion)

/-- Pure tensors have the product norm, with no finite-dimensionality assumption. -/
theorem pure_norm (A B : Obj) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    ‖V.pure A B x y‖ = ‖x‖ * ‖y‖ := by
  have h := V.pure_inner A B x x y y
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
    Real.norm_eq_abs, abs_norm, mul_pow] using congrArg norm h

@[simp]
theorem pure_smul_left (A B : Obj) (c : ℂ) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    V.pure A B (c • x) y = c • V.pure A B x y := by
  simp only [map_smul, smul_apply]

@[simp]
theorem pure_smul_right (A B : Obj) (c : ℂ) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    V.pure A B x (c • y) = c • V.pure A B x y := by
  rw [map_smul]

@[simp]
theorem pure_add_left (A B : Obj) (x x' : evolution.stateSpace A) (y : evolution.stateSpace B) :
    V.pure A B (x + x') y = V.pure A B x y + V.pure A B x' y := by
  simp only [map_add, add_apply]

@[simp]
theorem pure_add_right (A B : Obj) (x : evolution.stateSpace A) (y y' : evolution.stateSpace B) :
    V.pure A B x (y + y') = V.pure A B x y + V.pure A B x y' := by
  rw [map_add]

/-- Continuous linear maps out of a factorized state space are determined
by their values on pure tensors. -/
theorem ext_on_pure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {A B : Obj} {L M : evolution.stateSpace (disjointUnion.obj A B) →L[ℂ] G}
    (h : ∀ (x : evolution.stateSpace A) (y : evolution.stateSpace B), L (V.pure A B x y) = M (V.pure A B x y)) :
    L = M := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (V.pure_dense A B))
  rintro _ ⟨x, y, rfl⟩
  exact h x y

/-- Naturality of geometric disjoint union extends to arbitrary completed
arrows in each independent tensor factor. -/
theorem action_tensor (K : ∀ A B, HomKetData.{h,hb,e} evolution A B)
    {A B C E : Obj} (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction C E)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C) :
    (K (disjointUnion.obj A C) (disjointUnion.obj B E)).action (disjointUnion.tensor partitionFunction A B
      C E f g) (V.pure A C x y) =
      V.pure B E ((K A B).action f x) ((K C E).action g y) := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction g using (bordisms.homKernel partitionFunction C E).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
    | hsmul c a ha => simp only [map_smul, smul_apply, ha]
    | hket g =>
      rw [disjointUnion.tensor_ket, HomKetData.action_ket, HomKetData.action_ket,
        HomKetData.action_ket]
      exact V.naturality f g x y

end Factorization
end Wormholes.TracePairingData.EuclideanEvolution
