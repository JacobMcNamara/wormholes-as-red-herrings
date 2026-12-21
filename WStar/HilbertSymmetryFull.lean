module

public import WStar.HilbertSymmetry
public import WStar.HilbertFullness
public import WStar.ExtensionFaithful

/-!
# Fullness for the extended unitary action

Transport an intertwiner on the images of generators along the
restriction unitaries. Lifting the transported intertwiner on the
original category then gives fullness after W*-completion.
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

theorem restriction_symm_intertwines (X : A) (k : G) (x : E.functor.obj (I.obj X)) :
    (E.restrictionUnitary X).symm (E.liftedAction gen ρ nat (I.obj X) k x) =
      ρ X k ((E.restrictionUnitary X).symm x) := by
  apply (E.restrictionUnitary X).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← E.restriction_intertwines gen ρ nat,
    LinearIsometryEquiv.apply_symm_apply]

variable (full : ∀ X Y : A, ∀ T : F.obj X →L[ℂ] F.obj Y,
  (∀ k x, T (ρ X k x) = ρ Y k (T x)) → ∃ f : X ⟶ Y, F.map f = T)

include full

/-- Fullness on the included generators, expressed using the
extended action. -/
theorem full_restriction (X Y : A)
    (T : E.functor.obj (I.obj X) →L[ℂ] E.functor.obj (I.obj Y))
    (hT : ∀ k x, T (E.liftedAction gen ρ nat (I.obj X) k x) =
      E.liftedAction gen ρ nat (I.obj Y) k (T x)) :
    ∃ f : I.obj X ⟶ I.obj Y, E.functor.map f = T := by
  let L := (E.restrictionUnitary Y).symm.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp (E.restrictionUnitary X).toLinearIsometry.toContinuousLinearMap)
  have hL (k x) : L (ρ X k x) = ρ Y k (L x) := by
    change (E.restrictionUnitary Y).symm (T (E.restrictionUnitary X (ρ X k x))) =
      ρ Y k ((E.restrictionUnitary Y).symm (T (E.restrictionUnitary X x)))
    rw [← E.restriction_intertwines gen ρ nat, hT, E.restriction_symm_intertwines]
  obtain ⟨f, hf⟩ := full X Y L hL
  refine ⟨I.map f, ContinuousLinearMap.ext fun x => ?_⟩
  obtain ⟨z, rfl⟩ := (E.restrictionUnitary X).surjective x
  have h : E.functor.map (I.map f) (E.restrictionUnitary X z) =
      E.restrictionUnitary Y (F.map f z) := by
    simp only [restrictionUnitary, HilbertCat.linearIsometryEquivOfUnitary_apply]
    exact congrArg (fun u : F.obj X ⟶ E.functor.obj (I.obj Y) => u z)
      (E.restriction.hom.naturality f).symm
  rw [hf] at h
  exact h.trans ((E.restrictionUnitary Y).apply_symm_apply (T (E.restrictionUnitary X z)))

/-- Fullness onto all bounded intertwiners persists under normal
extension through a full generating inclusion. -/
theorem full_liftedAction [F.Faithful] (X Y : C)
    (T : E.functor.obj X →L[ℂ] E.functor.obj Y)
    (hT : ∀ k x, T (E.liftedAction gen ρ nat X k x) = E.liftedAction gen ρ nat Y k (T x)) :
    ∃ f : X ⟶ Y, E.functor.map f = T := by
  let := E.faithful gen
  exact gen.full_intertwiners E.normal (E.liftedAction gen ρ nat)
    (E.liftedAction_natural gen ρ nat) (E.full_restriction gen ρ nat full) X Y T hT

end WStar.Extension
