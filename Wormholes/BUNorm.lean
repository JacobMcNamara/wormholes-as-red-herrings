module

public import WStar.Family
public import Wormholes.BUSums

/-!
# Uniform operator norms on Hilbert-sum arrows

Composition and dagger on the bounded right-commutant intertwiners obey
the C*-norm laws. In particular, self-adjoint idempotents are contractions,
and composition with any fixed arrow is continuous.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : BUSum.{w} bordisms partitionFunction traceFolds}

/-- A nonnegative bound on ‖f_A‖ for every A bounds ‖f‖.
Nonnegativity also covers an empty indexing type. -/
theorem norm_le (f : X ⟶ Y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A : Obj, ‖f.val A‖ ≤ M) : ‖f‖ ≤ M :=
  lp.norm_le_of_forall_le
    (f := (show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) from f.val)) hM h

theorem comp_norm_le (f : X ⟶ Y) (g : Y ⟶ V) :
    ‖f ≫ g‖ ≤ ‖g‖ * ‖f‖ :=
  WStar.OperatorFamily.norm_comp_le f.val g.val
    (f ≫ g).val (fun _ => rfl)

@[simp]
theorem dagger_norm (f : X ⟶ Y) : ‖dagger f‖ = ‖f‖ :=
  WStar.OperatorFamily.norm_adjoint f.val (dagger f).val (fun _ => rfl)

/-- The rectangular C*-identity for Hilbert-sum arrows. -/
theorem cstar_identity (f : X ⟶ Y) : ‖f ≫ dagger f‖ = ‖f‖ ^ 2 :=
  WStar.OperatorFamily.norm_adjoint_comp_self f.val
    (f ≫ dagger f).val (fun _ => rfl)

/-- Every self-adjoint idempotent is a contraction, including the zero arrow. -/
theorem projector_norm_le (p : X ⟶ X) (h : p ≫ p = p) (hs : dagger p = p) :
    ‖p‖ ≤ 1 := by
  have hp := cstar_identity p
  rw [hs, h] at hp
  nlinarith [norm_nonneg p]

/-- Precomposition by a fixed arrow as a bounded complex linear map. -/
def precompCLM (f : X ⟶ Y) : (Y ⟶ V) →L[ℂ] (X ⟶ V) :=
  ({ toFun := fun g => f ≫ g
     map_add' := fun g k => by
       apply arrow_ext
       intro A x
       rfl
     map_smul' := fun c g => by
       apply arrow_ext
       intro A x
       rfl } : (Y ⟶ V) →ₗ[ℂ] (X ⟶ V)).mkContinuous ‖f‖
    (fun g => by
      change ‖f ≫ g‖ ≤ ‖f‖ * ‖g‖
      exact (comp_norm_le f g).trans_eq (mul_comm _ _))

@[simp]
theorem precompCLM_apply (f : X ⟶ Y) (g : Y ⟶ V) : precompCLM f g = f ≫ g := rfl

/-- Postcomposition by a fixed arrow as a bounded complex linear map. -/
def postcompCLM (g : Y ⟶ V) : (X ⟶ Y) →L[ℂ] (X ⟶ V) :=
  ({ toFun := fun f => f ≫ g
     map_add' := fun f k => by
       apply arrow_ext
       intro A x
       exact (g.val A).map_add (f.val A x) (k.val A x)
     map_smul' := fun c f => by
       apply arrow_ext
       intro A x
       exact (g.val A).map_smul c (f.val A x) } : (X ⟶ Y) →ₗ[ℂ] (X ⟶ V)).mkContinuous ‖g‖
    (fun f => comp_norm_le f g)

@[simp]
theorem postcompCLM_apply (g : Y ⟶ V) (f : X ⟶ Y) : postcompCLM g f = f ≫ g := rfl

theorem continuous_precomp (f : X ⟶ Y) : Continuous (fun g : Y ⟶ V => f ≫ g) :=
  (precompCLM f).continuous

theorem continuous_postcomp (g : Y ⟶ V) : Continuous (fun f : X ⟶ Y => f ≫ g) :=
  (postcompCLM g).continuous

end Wormholes.TracePairingData.BUSum
