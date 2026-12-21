module

public import Wormholes.HilbertPair
public import SuperHilbert.Grading

/-!
# The symmetry of the completed graded Hilbert tensor product

The exchange is constructed directly from the two gradings. On the
even summand of the second factor it interchanges the two factors.
On the odd summand it also applies parity to the first factor.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertTensor

open SuperHilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (grading₁ : Grading E) (grading₂ : Grading F)

def exchange : E →L[ℂ] F →L[ℂ] HilbertTensor F E :=
  (pure.comp (grading₂.component false)).flip +
    ((pure.comp (grading₂.component true)).flip.comp
      grading₁.parity.toContinuousLinearEquiv.toContinuousLinearMap)

theorem exchange_apply (x : E) (y : F) :
    exchange grading₁ grading₂ x y =
      pure (grading₂.component false y) x + pure (grading₂.component true y) (grading₁.parity x) := rfl

theorem exchange_inner (x x' : E) (y y' : F) :
    inner ℂ (exchange grading₁ grading₂ x y) (exchange grading₁ grading₂ x' y') =
      inner ℂ x x' * inner ℂ y y' := by
  have ortho := grading₂.inner_eq_zero_of_ne (grading₂.homogeneous_component true y)
    (grading₂.homogeneous_component false y') (by decide)
  conv_rhs =>
    rw [← grading₂.components_sum y, ← grading₂.components_sum y']
  simp only [exchange_apply, inner_add_left, inner_add_right, pure_inner, grading₁.parity.inner_map_map,
    grading₂.components_orthogonal, ortho, zero_mul, add_zero, zero_add]
  ring

theorem exchange_generates (x : E) (y : F) :
    pure y x = exchange grading₁ grading₂ x (grading₂.component false y) +
      exchange grading₁ grading₂ (grading₁.parity x) (grading₂.component true y) := by
  simp only [exchange_apply, grading₂.component_component, grading₁.involutive x,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, map_zero, zero_apply,
    add_zero, zero_add]
  conv_lhs => rw [← grading₂.components_sum y]
  rw [map_add, add_apply]

def exchangePair : HilbertPair E F (HilbertTensor F E) where
  pure := exchange grading₁ grading₂
  pure_inner := exchange_inner grading₁ grading₂
  pure_dense := by
    apply top_unique
    rw [← pure_dense (E := F) (F := E)]
    apply Submodule.topologicalClosure_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,x,rfl⟩
    rw [exchange_generates grading₁ grading₂]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨_,_,rfl⟩)
      (Submodule.subset_span ⟨_,_,rfl⟩)

/-- The Koszul braiding on the entire completed tensor product. -/
def koszul : HilbertTensor E F ≃ₗᵢ[ℂ] HilbertTensor F E :=
  (exchangePair grading₁ grading₂).toUnitary

theorem koszul_pure (x : E) (y : F) :
    koszul grading₁ grading₂ (pure x y) =
      pure (grading₂.component false y) x + pure (grading₂.component true y) (grading₁.parity x) :=
  (exchangePair grading₁ grading₂).toUnitary_pure x y

theorem koszul_homogeneous {p q : Bool} {x : E} {y : F}
    (hx : grading₁.Homogeneous p x) (hy : grading₂.Homogeneous q y) :
    koszul grading₁ grading₂ (pure x y) = (if p && q then (-1 : ℂ) else 1) • pure y x := by
  rw [koszul_pure,grading₂.component_of_homogeneous hy,grading₂.component_of_homogeneous hy,
    show grading₁.parity x = if p then -x else x from hx]
  cases p <;> cases q <;>
    simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, map_zero, zero_apply, zero_add, add_zero,
      one_smul, neg_smul, map_neg, neg_zero]

/-- A bounded operator out of the completed tensor is determined by
its values on pairs of homogeneous vectors, with all four parities. -/
theorem ext_on_homogeneous {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f g : HilbertTensor E F →L[ℂ] W}
    (h : ∀ (p q : Bool) x y, grading₁.Homogeneous p x → grading₂.Homogeneous q y →
      f (pure x y) = g (pure x y)) : f = g := by
  apply ext_on_pure
  intro x y
  rw [← grading₁.components_sum x, ← grading₂.components_sum y]
  simp only [map_add, add_apply]
  simp only [h _ _ _ _ (grading₁.homogeneous_component _ _) (grading₂.homogeneous_component _ _)]

theorem unitary_ext_on_homogeneous {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {f g : HilbertTensor E F ≃ₗᵢ[ℂ] W}
    (h : ∀ (p q : Bool) x y, grading₁.Homogeneous p x → grading₂.Homogeneous q y →
      f (pure x y) = g (pure x y)) : f = g := by
  have e : f.toContinuousLinearEquiv.toContinuousLinearMap =
      g.toContinuousLinearEquiv.toContinuousLinearMap := ext_on_homogeneous grading₁ grading₂ h
  exact LinearIsometryEquiv.ext fun x =>
    congrArg (fun z : HilbertTensor E F →L[ℂ] W => z x) e

theorem koszul_symm : (koszul grading₁ grading₂).symm = koszul grading₂ grading₁ := by
  apply unitary_ext_on_homogeneous grading₂ grading₁
  intro p q y x hy hx
  apply (koszul grading₁ grading₂).injective
  rw [LinearIsometryEquiv.apply_symm_apply, koszul_homogeneous grading₂ grading₁ hy hx,
    map_smul, koszul_homogeneous grading₁ grading₂ hx hy]
  cases p <;> cases q <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, neg_smul, one_smul, neg_neg]

theorem koszul_involutive (t : HilbertTensor E F) : koszul grading₂ grading₁ (koszul grading₁ grading₂ t) =
    t := by
  rw [← koszul_symm, LinearIsometryEquiv.symm_apply_apply]

end Wormholes.HilbertTensor
