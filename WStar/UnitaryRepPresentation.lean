module

public import WStar.UnitaryRepCStar
public import WStar.HilbertPresentation
public import WStar.NormalFaithful

/-!
# The coefficient predual on unitary representations

The equations for intertwiners cut out a weak-star closed subspace
of the bounded operators. Matrix coefficients restricted to that
subspace supply a predual. The forgetful functor is normal and
detects normality, so any natural strongly continuous action on a
normal Hilbert-space functor lifts it to a normal representation-
valued functor.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti WStar WStar.OperatorPredual

namespace SuperHilbert.UnitaryRep

universe h

variable {G : Type*} [Group G] [TopologicalSpace G] (X Y : UnitaryRep.{h} G)

theorem isClosed_intertwiners_weak :
    IsClosed {φ : WeakDual ℂ (Hilbert.duality X.space Y.space).pre |
      (Hilbert.duality X.space Y.space).weak.symm φ ∈ intertwiners X Y} := by
  let d := Hilbert.duality X.space Y.space
  let u (k : G) : X.space ⟶ X.space := (X.ρ k).toLinearIsometry.toContinuousLinearMap
  let v (k : G) : Y.space ⟶ Y.space := (Y.ρ k).toLinearIsometry.toContinuousLinearMap
  have eq : {φ : WeakDual ℂ d.pre | d.weak.symm φ ∈ intertwiners X Y} =
      ⋂ k, {φ | d.weak (u k ≫ d.weak.symm φ) = d.weak (d.weak.symm φ ≫ v k)} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, d.weak.injective.eq_iff]
    exact ⟨fun hp k => ContinuousLinearMap.ext (hp k),
      fun hp k x => congrArg (fun f : X.space ⟶ Y.space => f x) (hp k)⟩
  rw [eq]
  exact isClosed_iInter fun k => isClosed_eq
    (Hilbert.normal_precomp (Z := Y.space) (u k)) (Hilbert.normal_postcomp (X := X.space) (v k))

/-- Realize the intertwiners as a one-coordinate operator family. -/
def operators : Submodule ℂ (Family (fun _ : Unit => X.space) (fun _ : Unit => Y.space)) :=
  (intertwiners X Y).comap (lp.evalₗ (fun _ : Unit => X.space →L[ℂ] Y.space) (⊤ : ENNReal) ())

def singleton : ↥(intertwiners X Y) ≃ₗᵢ[ℂ] operators X Y where
  toFun f := ⟨Hilbert.singletonFamily X.space Y.space f.val, f.property⟩
  invFun f := ⟨f.val (), f.property⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply lp.ext
    funext i
    cases i
    rfl
  map_add' _ _ := by apply Subtype.ext; apply lp.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; apply lp.ext; rfl
  norm_map' f := (Hilbert.singleton X.space Y.space).norm_map f.val

theorem reconstruct_mem (φ : StrongDual ℂ (WStar.OperatorPredual.space (operators X Y))) :
    reconstruct (operators X Y) φ ∈ operators X Y := by
  intro k x
  exact reconstruct_intertwines (operators X Y) φ (a := ()) (b := ())
    (X.ρ k).toLinearIsometry.toContinuousLinearMap
    (Y.ρ k).toLinearIsometry.toContinuousLinearMap (fun f => f.property k) x

def duality : Duality (X ⟶ Y) where
  pre := WStar.OperatorPredual.space (operators X Y)
  eval := (singleton X Y).toLinearEquiv.trans (dualEquiv _ (reconstruct_mem X Y)).toLinearEquiv
  norm_eval f := (evaluate_norm _ _).trans ((singleton X Y).norm_map f)

theorem normal_inclusion :
    (duality X Y).Normal (Hilbert.duality X.space Y.space) (fun f => f.val) := by
  let i : ↥(operators X Y) →L[ℂ] ↥(Hilbert.operators X.space Y.space) :=
    (operators X Y).subtypeL.codRestrict _ (fun _ => Submodule.mem_top)
  refine continuous_evaluate_map (operators X Y) (Hilbert.operators X.space Y.space) i ?_
    (f := fun φ => singleton X Y ((duality X Y).weak.symm φ)) ?_
  · exact fun j x y => (matrixCoeff (operators X Y) j x y).property
  · change Continuous fun φ => (duality X Y).weak ((duality X Y).weak.symm φ)
    simp only [LinearEquiv.apply_symm_apply]
    exact continuous_id

theorem normal_of_inclusion {A : Type*} [AddCommGroup A] [Module ℂ A] [Norm A]
    (a : Duality A) (L : A →ₗ[ℂ] (X ⟶ Y)) {M : ℝ} (hL : ∀ x, ‖L x‖ ≤ M * ‖x‖)
    (hn : a.Normal (Hilbert.duality X.space Y.space) (fun x => (L x).val)) :
    a.Normal (duality X Y) L :=
  a.normal_of_injective (duality X Y) (Hilbert.duality X.space Y.space) L hL
    ((forget G).mapLinearMap ℂ) (normal_inclusion X Y) (forget G).map_injective hn

variable (G)

/-- The standard coefficient presentation on the category of
strongly continuous unitary representations. -/
def presentation : Presentation (UnitaryRep.{h} G) where
  hom := duality
  precomp {X Y Z} f := normal_of_inclusion X Z (duality Y Z) (Linear.leftComp ℂ Z f)
    (CStarCategory.norm_comp_le f)
    ((Hilbert.normal_precomp (Z := Z.space) f.val).comp (normal_inclusion Y Z))
  postcomp {X Y Z} g := normal_of_inclusion X Z (duality X Y) (Linear.rightComp ℂ X g)
    (M := ‖g‖) (fun f => (CStarCategory.norm_comp_le f g).trans_eq (mul_comm _ _))
    ((Hilbert.normal_postcomp (X := X.space) g.val).comp (normal_inclusion X Y))

theorem category : WStarCategory (UnitaryRep.{h} G) := (presentation G).category

theorem normal_forget :
    (presentation.{h} G).Normal Hilbert.presentation (forget G) :=
  normal_inclusion

variable {G} {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {preduals : Presentation C} (F : C ⥤ HilbertCat.{0,h} ℂ) [F.Additive] [F.Linear ℂ]
  [F.PreservesDagger] (ρ : ∀ X : C, G →* ((F.obj X) ≃ₗᵢ[ℂ] F.obj X))
  (nat : ∀ {X Y} (f : X ⟶ Y) (k : G) x, F.map f (ρ X k x) = ρ Y k (F.map f x))
  (cont : ∀ X x, Continuous (fun g => ρ X g x))

/-- The lift through a natural unitary action preserves normality. -/
theorem normal_induced (n : preduals.Normal Hilbert.presentation F) :
    preduals.Normal (presentation G) (induced F ρ nat cont) :=
  (normal_forget G).of_comp_faithful n

end SuperHilbert.UnitaryRep
