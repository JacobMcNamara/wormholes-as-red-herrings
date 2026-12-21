module

public import WStar.Family
public import Wormholes.VonNeumannCategory
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The norm on 𝒞_BU^vN(A → B)

The uniformly bounded families in (7.23) embed linearly into the
ℓ∞ product of the operator spaces indexed by X. The induced norm
is sup_X ‖T_X‖. We verify boundedness of composition, isometry
of the adjoint and the C*-identity.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The uniform bound on (7.23) gives a linear map to the ℓ∞ product. -/
def vNToLp (A B : Obj) : vNHom partitionFunction traceFolds A B →ₗ[ℂ]
    lp (fun X : Obj => bordisms.HSHom partitionFunction X A →L[ℂ] bordisms.HSHom partitionFunction X B)
      (⊤ : ENNReal) where
  toFun T := ⟨T.val, memℓp_infty (by
    obtain ⟨M, hM⟩ := T.property.1
    exact ⟨M, fun x hx => by obtain ⟨X, rfl⟩ := hx; exact hM X⟩)⟩
  map_add' T U := by apply lp.ext; rfl
  map_smul' c T := by apply lp.ext; rfl

theorem vNToLp_injective (A B : Obj) : Function.Injective (vNToLp partitionFunction traceFolds A B) := by
  intro T U h
  apply Subtype.ext
  funext X
  exact congrArg
    (fun f : lp (fun Y : Obj => bordisms.HSHom partitionFunction Y A →L[ℂ] bordisms.HSHom partitionFunction
      Y B) (⊤ : ENNReal) => f X) h

/-- The normed group structure on the actual double-commutant hom subtype. -/
instance vNNormedAddCommGroup (A B : Obj) :
    NormedAddCommGroup (vNHom partitionFunction traceFolds A B) :=
  NormedAddCommGroup.induced _ _ (vNToLp partitionFunction traceFolds A B).toAddMonoidHom
    (vNToLp_injective partitionFunction traceFolds A B)

/-- Complex scalar multiplication is compatible with the uniform norm. -/
instance vNNormedSpace (A B : Obj) : NormedSpace ℂ (vNHom partitionFunction traceFolds A B) :=
  NormedSpace.induced ℂ _ _ (vNToLp partitionFunction traceFolds A B)

/-- The norm of T is sup_X ‖T_X‖. -/
theorem vN_norm_eq_iSup (T : vNHom partitionFunction traceFolds A B) :
    ‖T‖ = ⨆ X : Obj, ‖T.val X‖ := rfl

/-- Evaluation at any fixed X is contractive. -/
theorem vN_norm_apply_le (T : vNHom partitionFunction traceFolds A B) (X : Obj) :
    ‖T.val X‖ ≤ ‖T‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (vNToLp partitionFunction traceFolds A B T) X

/-- A common pointwise bound bounds the uniform norm. The source object
supplies nonemptiness, so no separate nonnegative-bound hypothesis is needed. -/
theorem vN_norm_le (T : vNHom partitionFunction traceFolds A B) {M : ℝ}
    (hM : ∀ X : Obj, ‖T.val X‖ ≤ M) : ‖T‖ ≤ M := by
  let : Nonempty Obj := ⟨A⟩
  exact lp.norm_le_of_forall_le' (f := vNToLp partitionFunction traceFolds A B T) M hM

theorem vN_norm_le_iff (T : vNHom partitionFunction traceFolds A B) (M : ℝ) :
    ‖T‖ ≤ M ↔ ∀ X : Obj, ‖T.val X‖ ≤ M :=
  ⟨fun h X => (vN_norm_apply_le partitionFunction traceFolds T X).trans h, vN_norm_le partitionFunction
    traceFolds T⟩

/-- The left regular action of a Hilbert–Schmidt morphism, extending
the canonical map (7.24) through the quotient by null morphisms. -/
def vNOfHS (x : bordisms.HSHom partitionFunction A B) : vNHom partitionFunction traceFolds A B :=
  ⟨regularL partitionFunction traceFolds x, regularL_inBicommutant partitionFunction traceFolds x⟩

theorem vNOfHS_norm_le (x : bordisms.HSHom partitionFunction A B) : ‖vNOfHS partitionFunction traceFolds x‖ ≤
    ‖x‖ := by
  apply vN_norm_le partitionFunction traceFolds
  intro X
  exact left_norm_le partitionFunction traceFolds X x

/-- Composition on the normed double-commutant hom spaces. -/
def vNComp (T : vNHom partitionFunction traceFolds A B) (U : vNHom partitionFunction traceFolds B C) :
    vNHom partitionFunction traceFolds A C :=
  ⟨fun X => (U.val X).comp (T.val X), inBicommutant_comp partitionFunction traceFolds T.property U.property⟩

/-- The hom-space adjoint, reversing source and target. -/
def vNAdjoint (T : vNHom partitionFunction traceFolds A B) : vNHom partitionFunction traceFolds B A :=
  ⟨leftFamilyAdjoint partitionFunction T.val, inBicommutant_adjoint partitionFunction traceFolds T.property⟩

theorem vNComp_norm_le (T : vNHom partitionFunction traceFolds A B) (U : vNHom partitionFunction traceFolds
    B C) :
    ‖vNComp partitionFunction traceFolds T U‖ ≤ ‖U‖ * ‖T‖ :=
  WStar.OperatorFamily.norm_comp_le (vNToLp partitionFunction traceFolds A B T)
    (vNToLp partitionFunction traceFolds B C U)
    (vNToLp partitionFunction traceFolds A C (vNComp partitionFunction traceFolds T U)) (fun _ => rfl)

@[simp]
theorem vNAdjoint_norm (T : vNHom partitionFunction traceFolds A B) :
    ‖vNAdjoint partitionFunction traceFolds T‖ = ‖T‖ :=
  WStar.OperatorFamily.norm_adjoint (vNToLp partitionFunction traceFolds A B T)
    (vNToLp partitionFunction traceFolds B A (vNAdjoint partitionFunction traceFolds T)) (fun _ => rfl)

/-- The C*-identity for a rectangular double-commutant arrow. -/
theorem vN_cstar_identity (T : vNHom partitionFunction traceFolds A B) :
    ‖vNComp partitionFunction traceFolds T (vNAdjoint partitionFunction traceFolds T)‖ = ‖T‖ ^ 2 :=
  WStar.OperatorFamily.norm_adjoint_comp_self (vNToLp partitionFunction traceFolds A B T)
    (vNToLp partitionFunction traceFolds A A (vNComp partitionFunction traceFolds T
      (vNAdjoint partitionFunction traceFolds T))) (fun _ => rfl)

end Wormholes.TracePairingData
