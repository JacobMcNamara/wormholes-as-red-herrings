module

public import Wormholes.BUCauchyCompletion
public import Wormholes.BUNorm

/-!
# Complete operator norms on the projection completion

The two support equations are closed in the Banach space of ambient
Hilbert-sum arrows. Consequently the actual `CBU` hom spaces are Banach
spaces with the inherited uniform operator norm. The dagger and
composition retain the C*-norm identities, and the inclusion of Hilbert
sums is isometric on every hom space.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds}

/-- The supported arrows have the subspace norm of their ambient bounded arrows. -/
instance homNormedAddCommGroup (X Y : CBU.{w} bordisms partitionFunction traceFolds) : NormedAddCommGroup (X ⟶
    Y) :=
  inferInstanceAs (NormedAddCommGroup ↥(supportedSubmodule X Y))

instance homNormedSpace (X Y : CBU.{w} bordisms partitionFunction traceFolds) : NormedSpace ℂ (X ⟶ Y) :=
  inferInstanceAs (NormedSpace ℂ ↥(supportedSubmodule X Y))

/-- Both fixed-projection support conditions are closed equations. -/
theorem supported_closed (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    IsClosed (supportedSubmodule X Y : Set (X.ambient ⟶ Y.ambient)) := by
  change IsClosed
    ({f : X.ambient ⟶ Y.ambient | X.projector ≫ f = f} ∩
      {f : X.ambient ⟶ Y.ambient | f ≫ Y.projector = f})
  exact (isClosed_eq (BUSum.continuous_precomp X.projector) continuous_id).inter
    (isClosed_eq (BUSum.continuous_postcomp Y.projector) continuous_id)

instance supportedCompleteSpace (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    CompleteSpace ↥(supportedSubmodule X Y) :=
  (supported_closed X Y).completeSpace_coe

/-- Every supported hom space is complete in its uniform operator norm. -/
instance homCompleteSpace (X Y : CBU.{w} bordisms partitionFunction traceFolds) : CompleteSpace (X ⟶ Y) :=
  supportedCompleteSpace X Y

@[simp] theorem norm_val (f : X ⟶ Y) : ‖f.val‖ = ‖f‖ := rfl

/-- Forgetting support is a linear isometry into the ambient hom space. -/
def ambientIsometry (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗᵢ[ℂ] (X.ambient ⟶ Y.ambient) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem norm_eq_iSup (f : X ⟶ Y) : ‖f‖ = ⨆ A : Obj, ‖f.val.val A‖ := rfl

theorem norm_at_le (f : X ⟶ Y) (A : Obj) : ‖f.val.val A‖ ≤ ‖f‖ :=
  BUSum.norm_at_le f.val A

theorem norm_le (f : X ⟶ Y) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ A : Obj, ‖f.val.val A‖ ≤ M) : ‖f‖ ≤ M :=
  BUSum.norm_le f.val hM h

theorem comp_norm_le (f : X ⟶ Y) (g : Y ⟶ V) : ‖f ≫ g‖ ≤ ‖g‖ * ‖f‖ :=
  BUSum.comp_norm_le f.val g.val

@[simp] theorem dagger_norm (f : X ⟶ Y) : ‖dagger f‖ = ‖f‖ :=
  BUSum.dagger_norm f.val

/-- The rectangular C*-identity for the projection-completed category. -/
theorem cstar_identity (f : X ⟶ Y) : ‖f ≫ dagger f‖ = ‖f‖ ^ 2 :=
  BUSum.cstar_identity f.val

theorem id_norm_le (X : CBU.{w} bordisms partitionFunction traceFolds) : ‖𝟙 X‖ ≤ 1 :=
  BUSum.projector_norm_le X.projector X.idempotent X.self

theorem projector_norm_le (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    ‖e‖ ≤ 1 := by
  have h := cstar_identity e
  rw [hs, he] at h
  nlinarith [norm_nonneg e]

@[simp] theorem inclusion_norm {A B : BUSum.{w} bordisms partitionFunction traceFolds} (f : A ⟶ B) :
    ‖inclusion.map f‖ = ‖f‖ := rfl

/-- The fully faithful inclusion is isometric on each complex hom space. -/
def inclusionHomIsometry (A B : BUSum.{w} bordisms partitionFunction traceFolds) :
    (A ⟶ B) →ₗᵢ[ℂ] (ofSum A ⟶ ofSum B) where
  toFun := inclusion.map
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

end Wormholes.TracePairingData.CBU
