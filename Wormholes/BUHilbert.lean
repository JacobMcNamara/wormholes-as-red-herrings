module

public import Wormholes.BUCornerNorm
public import Wormholes.BUCornerSum
public import Wormholes.ProjectionRange
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The Hilbert spaces of a projected sum

For each auxiliary boundary, pass to the closed Hilbert range of the
support projection. These actions are jointly faithful and norming. On
the ranges the identities act as ordinary identities and the orthogonal
sums converge strongly to them.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 70000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

/-- The regular Hilbert space with the support condition imposed. -/
abbrev overlapSpace (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) : Type _ :=
    ↥(projSpace (X.projector.val A))

local instance instHMulAction (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    MulAction ℂ (X.overlapSpace A) :=
  (inferInstance : Module ℂ ↥(projSpace (X.projector.val A))).toDistribMulAction.toMulAction

theorem projector_idem (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    (X.projector.val A).comp (X.projector.val A) = X.projector.val A :=
  congrArg (fun t : X.ambient ⟶ X.ambient => t.val A) X.idempotent

theorem projector_adjoint (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    (X.projector.val A).adjoint = X.projector.val A :=
  congrArg (fun t : X.ambient ⟶ X.ambient => t.val A) X.self

theorem support_left (f : X ⟶ Y) (A : Obj) :
    (Y.projector.val A).comp (f.val.val A) = f.val.val A :=
  congrArg (fun t : X.ambient ⟶ Y.ambient => t.val A) f.property.2

theorem support_right (f : X ⟶ Y) (A : Obj) :
    (f.val.val A).comp (X.projector.val A) = f.val.val A :=
  congrArg (fun t : X.ambient ⟶ Y.ambient => t.val A) f.property.1

def act (f : X ⟶ Y) (A : Obj) : X.overlapSpace A →L[ℂ] Y.overlapSpace A :=
  projRestrict (X.projector.val A) (Y.projector.val A) (f.val.val A)

@[simp] theorem act_apply (f : X ⟶ Y) (A : Obj) (x : X.overlapSpace A) :
    (act f A x : Y.ambient.overlapSpace A) = f.val.val A x :=
  projRestrict_apply _ _ _ (support_left f A) x

@[simp] theorem act_id (X : CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) :
    act (𝟙 X) A = ContinuousLinearMap.id ℂ (X.overlapSpace A) :=
  projRestrict_self (X.projector.val A)

@[simp] theorem act_comp (f : X ⟶ Y) (g : Y ⟶ V) (A : Obj) :
    act (f ≫ g) A = (act g A).comp (act f A) :=
  projRestrict_comp (X.projector.val A) (Y.projector.val A) (V.projector.val A) (f.val.val A) (g.val.val A)
    (support_left f A)

@[simp] theorem act_dagger (f : X ⟶ Y) (A : Obj) :
    act (dagger f) A = (act f A).adjoint :=
  projRestrict_adjoint (X.projector.val A) (Y.projector.val A) (f.val.val A)

@[simp] theorem act_add (f g : X ⟶ Y) (A : Obj) :
    act (f + g) A = act f A + act g A :=
  projRestrict_add (X.projector.val A) (Y.projector.val A) (f.val.val A) (g.val.val A)

@[simp] theorem act_smul (c : ℂ) (f : X ⟶ Y) (A : Obj) :
    act (c • f) A = c • act f A :=
  projRestrict_smul (X.projector.val A) (Y.projector.val A) c (f.val.val A)

theorem act_norm (f : X ⟶ Y) (A : Obj) : ‖act f A‖ = ‖f.val.val A‖ :=
  projRestrict_norm _ _ _ (projector_idem X A) (projector_adjoint X A) (support_right f A) (support_left f A)

theorem norm_eq_iSup_act (f : X ⟶ Y) : ‖f‖ = ⨆ A, ‖act f A‖ := by
  simp only [act_norm, norm_eq_iSup]

theorem act_ext {f g : X ⟶ Y} (h : ∀ A, act f A = act g A) : f = g := by
  apply hom_ext
  apply BUSum.arrow_ext
  intro A x
  have he (t : X ⟶ Y) : (projInclusion (Y.projector.val A)).comp
      ((act t A).comp (projRetract (X.projector.val A) (projector_idem X A))) = t.val.val A :=
    projRestrict_recover _ _ _ (projector_idem X A) (support_right t A) (support_left t A)
  rw [← he f, ← he g, h A]

theorem act_positive (f : X ⟶ Y) (A : Obj) :
    (act (f ≫ dagger f) A).IsPositive := by
  rw [act_comp, act_dagger]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

theorem hasSum_act_of_ambient {ι : Type*} (f : ι → (X ⟶ X)) (A : Obj) (x : X.overlapSpace A)
    (h : HasSum (fun i => (f i).val.val A (x : X.ambient.overlapSpace A)) (X.projector.val A x)) :
    HasSum (fun i => act (f i) A x) x := by
  rw [projSpace_fixed (X.projector.val A) x] at h
  have hh := (projInclusion (X.projector.val A)).adjoint.hasSum h
  rw [projInclusion_adjoint_apply] at hh
  exact hh

theorem hasSum_act {ι : Type w} (F : ι → CBU.{w} bordisms partitionFunction traceFolds) (A : Obj) (x :
    (sum F).overlapSpace A) :
    HasSum (fun i => act (dagger (ιSum F i) ≫ ιSum F i) A x) x :=
  hasSum_act_of_ambient (X := sum F) (fun i => dagger (ιSum F i) ≫ ιSum F i) A x
    (hasSum_ιSum_dagger F A x)

end Wormholes.TracePairingData.CBU
