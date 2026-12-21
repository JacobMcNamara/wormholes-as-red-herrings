module

public import Wormholes.VonNeumannDagger
public import Wormholes.LpOperator

/-!
# Orthogonal direct sums in the W*-Cauchy completion (§7.4)

Write X = ⨁ᵢ Bᵢ with Bᵢ spatial manifolds. For any spatial manifold A
the Hilbert space ⟨⟨A | X⟩⟩ is ⨁ᵢ ℋ_{Bᵢ ⊔ Ā}. Each element of the
commutant in (7.20) acts on the A variable, one summand at a time.
Morphisms X → Y are uniformly bounded families of operators
⟨⟨A | X⟩⟩ → ⟨⟨A | Y⟩⟩ intertwining these actions, as in (7.23).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

/-- A formal orthogonal direct sum ⨁ᵢ Bᵢ. Different indices may give
the same spatial manifold. The multiplicity is part of the sum. -/
structure BUSum (bordisms : TracePairingData reflection) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) where
  Index : Type w
  summand : Index → Obj

namespace BUSum

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 700000

variable {X Y V : BUSum.{w} bordisms partitionFunction traceFolds}

/-- The Hilbert space ⟨⟨A | X⟩⟩, computed using (7.29). -/
abbrev overlapSpace (X : BUSum bordisms partitionFunction traceFolds) (A : Obj) : Type _ :=
  lp (fun i : X.Index => bordisms.HSHom partitionFunction A (X.summand i)) 2

instance instHGroup (X : BUSum bordisms partitionFunction traceFolds) (A : Obj) : NormedAddCommGroup
    (X.overlapSpace A) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun i : X.Index => bordisms.HSHom partitionFunction A
    (X.summand i)) 2))
instance instHInner (X : BUSum bordisms partitionFunction traceFolds) (A : Obj) : InnerProductSpace ℂ
    (X.overlapSpace A) :=
  inferInstanceAs (InnerProductSpace ℂ (lp (fun i : X.Index => bordisms.HSHom partitionFunction A
    (X.summand i)) 2))
instance instHComplete (X : BUSum bordisms partitionFunction traceFolds) (A : Obj) :
    CompleteSpace (X.overlapSpace A) :=
  inferInstanceAs (CompleteSpace (lp (fun i : X.Index => bordisms.HSHom partitionFunction A (X.summand i)) 2))

/-- Diagonal right action on a sum. -/
def right (X : BUSum bordisms partitionFunction traceFolds) {A B : Obj} (rightFamily :
    bordisms.RightFamily partitionFunction A B)
    (h : InCommutant partitionFunction traceFolds rightFamily) : X.overlapSpace B →L[ℂ] X.overlapSpace A :=
  lpMap (fun i => rightFamily (X.summand i)) (by
    obtain ⟨M, hM⟩ := h.1
    exact ⟨M, fun i => hM (X.summand i)⟩)

@[simp]
theorem right_apply (X : BUSum bordisms partitionFunction traceFolds) {A B : Obj} (rightFamily :
    bordisms.RightFamily partitionFunction A B)
    (h : InCommutant partitionFunction traceFolds rightFamily) (x : X.overlapSpace B) (i : X.Index) :
    X.right rightFamily h x i = rightFamily (X.summand i) (x i) := rfl

theorem right_adjoint (X : BUSum bordisms partitionFunction traceFolds) {A B : Obj} (rightFamily :
    bordisms.RightFamily partitionFunction A B)
    (h : InCommutant partitionFunction traceFolds rightFamily) :
    (X.right rightFamily h).adjoint = X.right (rightFamilyAdjoint partitionFunction rightFamily)
      (inCommutant_adjoint partitionFunction traceFolds h) :=
  lpMap_adjoint _ _

/-- Uniformly bounded rectangular matrices of operators on the regular sums. -/
def Family (X Y : BUSum bordisms partitionFunction traceFolds) : Type _ :=
  lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal)

instance instFamilyGroup (X Y : BUSum bordisms partitionFunction traceFolds) : NormedAddCommGroup (Family X Y) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal)))
instance instFamilyNormed (X Y : BUSum bordisms partitionFunction traceFolds) : NormedSpace ℂ (Family X Y) :=
  inferInstanceAs (NormedSpace ℂ (lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal)))

private theorem completeOperators {ι : Type*} (E F : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    [∀ i, CompleteSpace (F i)] :
    CompleteSpace (lp (fun i => E i →L[ℂ] F i) (⊤ : ENNReal)) := inferInstance

instance instFamilyComplete (X Y : BUSum bordisms partitionFunction traceFolds) : CompleteSpace (Family X Y) :=
  completeOperators X.overlapSpace Y.overlapSpace

instance instFamilyCoe (X Y : BUSum bordisms partitionFunction traceFolds) :
    CoeFun (Family X Y) (fun _ => ∀ A, X.overlapSpace A →L[ℂ] Y.overlapSpace A) where
  coe f := (show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) from f).val

/-- The bounded intertwiners of the diagonal right commutant. -/
def arrows (X Y : BUSum bordisms partitionFunction traceFolds) : Submodule ℂ (Family X Y) where
  carrier := {T | ∀ (A B : Obj) (rightFamily : bordisms.RightFamily partitionFunction A B)
    (h : InCommutant partitionFunction traceFolds rightFamily)
    (x : X.overlapSpace B), T A (X.right rightFamily h x) = Y.right rightFamily h (T B x)}
  zero_mem' := by
    intro A B rightFamily h x
    exact (map_zero (Y.right rightFamily h)).symm
  add_mem' := by
    intro T V hT hV A B rightFamily h x
    change (T A + V A) _ = Y.right rightFamily h ((T B + V B) x)
    simp only [add_apply, hT A B rightFamily h x, hV A B rightFamily h x, map_add]
  smul_mem' := by
    intro c T hT A B rightFamily h x
    change (c • T A) _ = Y.right rightFamily h ((c • T B) x)
    simp only [smul_apply, hT A B rightFamily h x, map_smul]

theorem arrows_closed (X Y : BUSum bordisms partitionFunction traceFolds) : IsClosed (arrows X Y :
    Set (Family X Y)) := by
  change IsClosed {T : Family X Y | ∀ (A B : Obj) (rightFamily : bordisms.RightFamily partitionFunction A B)
    (h : InCommutant partitionFunction traceFolds rightFamily) (x : X.overlapSpace B),
      T A (X.right rightFamily h x) = Y.right rightFamily h (T B x)}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun A => isClosed_iInter fun B =>
    isClosed_iInter fun rightFamily => isClosed_iInter fun h => isClosed_iInter fun x => ?_
  have hc (A : Obj) : Continuous (fun T : Family X Y => T A) :=
    (lp.evalCLM ℂ (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) A).continuous
  exact isClosed_eq ((hc A).clm_apply continuous_const)
    ((Y.right rightFamily h).continuous.comp ((hc B).clm_apply continuous_const))

instance (X Y : BUSum bordisms partitionFunction traceFolds) : CompleteSpace ↥(arrows X Y) :=
  (arrows_closed X Y).completeSpace_coe

/-- Assemble a bounded family into an arrow. -/
def mkHom (f : ∀ A : Obj, X.overlapSpace A →L[ℂ] Y.overlapSpace A) {M : ℝ} (hb : ∀ A, ‖f A‖ ≤ M)
    (hc : ∀ (A B : Obj) (rightFamily : bordisms.RightFamily partitionFunction A B)
      (h : InCommutant partitionFunction traceFolds rightFamily)
      (x : X.overlapSpace B), f A (X.right rightFamily h x) = Y.right rightFamily h (f B x)) : arrows X Y := by
  exact ⟨(show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) from ⟨f,
    memℓp_infty ⟨M, by rintro _ ⟨A,rfl⟩; exact hb A⟩⟩), hc⟩

theorem norm_at_le (f : arrows X Y) (A : Obj) : ‖f.val A‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A)
    (⊤ : ENNReal) from f.val) A

@[ext]
theorem arrow_ext {f g : arrows X Y} (h : ∀ A x, f.val A x = g.val A x) : f = g :=
  Subtype.ext (lp.ext (E := fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (p := ⊤) (funext fun A =>
    ContinuousLinearMap.ext (h A)))

instance : Category (BUSum.{w} bordisms partitionFunction traceFolds) where
  Hom X Y := ↥(arrows X Y)
  id X := mkHom (fun A => ContinuousLinearMap.id ℂ (X.overlapSpace A))
    (fun _ => ContinuousLinearMap.norm_id_le) (by intros; rfl)
  comp f g := mkHom (fun A => (g.val A).comp (f.val A))
    (fun A => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (norm_at_le g A) (norm_at_le f A) (norm_nonneg _) (norm_nonneg _))) (by
      intro A B U h x
      simp only [ContinuousLinearMap.comp_apply, f.property A B U h x, g.property A B U h])
  id_comp f := arrow_ext (by intros; rfl)
  comp_id f := arrow_ext (by intros; rfl)
  assoc f g k := arrow_ext (by intros; rfl)

instance (X Y : BUSum.{w} bordisms partitionFunction traceFolds) : NormedAddCommGroup (X ⟶ Y) :=
  inferInstanceAs (NormedAddCommGroup ↥(arrows X Y))

instance (X Y : BUSum.{w} bordisms partitionFunction traceFolds) : NormedSpace ℂ (X ⟶ Y) :=
  inferInstanceAs (NormedSpace ℂ ↥(arrows X Y))

instance (X Y : BUSum.{w} bordisms partitionFunction traceFolds) : CompleteSpace (X ⟶ Y) :=
  inferInstanceAs (CompleteSpace (arrows X Y))

instance : Preadditive (BUSum.{w} bordisms partitionFunction traceFolds) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(arrows X Y))
  add_comp X Y V f g k := by
    apply arrow_ext
    intro A x
    exact (k.val A).map_add (f.val A x) (g.val A x)
  comp_add X Y V f g k := arrow_ext (by intros; rfl)

instance : Linear ℂ (BUSum.{w} bordisms partitionFunction traceFolds) where
  homModule X Y := inferInstanceAs (Module ℂ ↥(arrows X Y))
  smul_comp X Y V c f g := by
    apply arrow_ext
    intro A x
    exact (g.val A).map_smul c (f.val A x)
  comp_smul X Y V c f g := arrow_ext (by intros; rfl)

@[simp] theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ V) (A : Obj) (x : X.overlapSpace A) :
    (f ≫ g).val A x = g.val A (f.val A x) := rfl

@[simp] theorem id_apply (A : Obj) (x : X.overlapSpace A) : (𝟙 X : arrows X X).val A x = x := rfl

/-- The right commutant is adjoint-closed, so the Hilbert adjoint again intertwines. -/
def dagger (f : X ⟶ Y) : Y ⟶ X :=
  mkHom (X := Y) (Y := X) (M := ‖f‖) (fun A => (f.val A).adjoint)
    (fun A => by rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_at_le f A) (by
      intro A B U h x
      have e : (f.val B).comp (X.right U h).adjoint =
          (Y.right U h).adjoint.comp (f.val A) := by
        rw [right_adjoint, right_adjoint]
        exact ContinuousLinearMap.ext (f.property _ _ _ _)
      have e' := congrArg ContinuousLinearMap.adjoint e
      simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at e'
      exact DFunLike.congr_fun e'.symm x)

@[simp] theorem dagger_apply (f : X ⟶ Y) (A : Obj) :
    (dagger f).val A = (f.val A).adjoint := rfl

@[simp] theorem dagger_dagger (f : X ⟶ Y) : dagger (dagger f) = f := by
  apply arrow_ext
  intro A x
  rw [dagger_apply, dagger_apply, ContinuousLinearMap.adjoint_adjoint]

@[simp] theorem dagger_id (X : BUSum.{w} bordisms partitionFunction traceFolds) : dagger (𝟙 X) = 𝟙 X := by
  apply arrow_ext
  intro A x
  change (ContinuousLinearMap.id ℂ (X.overlapSpace A)).adjoint x = x
  rw [ContinuousLinearMap.adjoint_id]
  rfl

@[simp] theorem dagger_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    dagger (f ≫ g) = dagger g ≫ dagger f := by
  apply arrow_ext
  intro A x
  exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_comp (g.val A) (f.val A)) x

end BUSum
end Wormholes.TracePairingData
