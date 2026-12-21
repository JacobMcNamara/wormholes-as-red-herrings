module

public import WStar.HilbertActionContinuous
public import WStar.HilbertSymmetryFull
public import WStar.HilbertRealization

/-!
# Essential surjectivity for the lifted symmetry

The totality test can be made with intertwiners out of the original
spaces. The inverse restriction unitaries transport them to the
spaces of the extended action without changing their ranges.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.Extension

universe w h

variable {A C : Type*} [Category* A] [Category* C]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C]
  [DaggerCategory A] [DaggerCategory C]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ HilbertCat.{0,h} ℂ} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals : Presentation C}
  (E : Extension preduals Hilbert.presentation I F) (gen : Generates.{w} I)
  {G : Type*} [Group G] (ρ : ∀ X : A, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
  (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))

set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 60000

variable {W : Type h} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace W] in
theorem dense_restriction (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (dense : Dense (Submodule.span ℂ {x : W | ∃ i, ∃ T : F.obj i →L[ℂ] W,
      (∀ k y, T (ρ i k y) = σ k (T y)) ∧ ∃ y, T y = x} : Set W)) :
    Dense (Submodule.span ℂ {x : W | ∃ i, ∃ T : E.functor.obj (I.obj i) →L[ℂ] W,
      (∀ k y, T (E.liftedAction gen ρ nat (I.obj i) k y) = σ k (T y)) ∧ ∃ y, T y = x} : Set W) := by
  apply dense.mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_mono
  rintro _ ⟨i, T, hT, y, rfl⟩
  refine ⟨i, T.comp (E.restrictionUnitary i).symm.toLinearIsometry.toContinuousLinearMap,
    ?_, E.restrictionUnitary i y, ?_⟩
  · intro k x
    exact (congrArg T (E.restriction_symm_intertwines gen ρ nat i k x)).trans (hT k _)
  · exact congrArg T ((E.restrictionUnitary i).symm_apply_apply y)

variable (full : ∀ X Y : A, ∀ T : F.obj X →L[ℂ] F.obj Y,
  (∀ k x, T (ρ X k x) = ρ Y k (T x)) → ∃ f : X ⟶ Y, F.map f = T)

include full

/-- Realize a unitary representation as the lifted action on some
object of the W*-completion. -/
theorem realize_liftedAction [F.Faithful]
    (c : IsCauchyComplete.{h} C) (σ : G →* (W ≃ₗᵢ[ℂ] W))
    (dense : Dense (Submodule.span ℂ {x : W | ∃ i, ∃ T : F.obj i →L[ℂ] W,
      (∀ k y, T (ρ i k y) = σ k (T y)) ∧ ∃ y, T y = x} : Set W)) :
    ∃ X : C, ∃ U : (E.functor.obj X) ≃ₗᵢ[ℂ] W,
      ∀ k x, U (E.liftedAction gen ρ nat X k x) = σ k (U x) := by
  let := E.faithful gen
  exact gen.realize_intertwiners E.normal (E.liftedAction gen ρ nat)
    (E.liftedAction_natural gen ρ nat) (E.full_restriction gen ρ nat full)
    c σ (E.dense_restriction gen ρ nat σ dense)

end WStar.Extension
