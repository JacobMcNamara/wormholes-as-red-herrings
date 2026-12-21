module

public import Wormholes.ProjectorImage
public import Wormholes.VonNeumannCompleteness

/-!
# Complete supported hom spaces

The supported arrows between projection objects carry the same uniform
operator norm as the double commutant. Their support equations define a
closed subspace, so these hom spaces are complete. Composition and dagger
retain the operator-norm bound and C*-identity.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Forget only the two support conditions of a projection-object arrow. -/
def cornerToVn (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    supportedSubmodule partitionFunction traceFolds X Y →ₗ[ℂ] vNHom partitionFunction traceFolds X.obj
      Y.obj where
  toFun f := ⟨f.val, f.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cornerToVn_injective (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    Function.Injective (cornerToVn partitionFunction traceFolds X Y) := by
  intro f g h
  apply Subtype.ext
  exact congrArg (fun k : vNHom partitionFunction traceFolds X.obj Y.obj => k.val) h

/-- Supported arrows inherit the uniform operator norm of the double commutant. -/
instance supportedNormedAddCommGroup (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    NormedAddCommGroup (supportedSubmodule partitionFunction traceFolds X Y) :=
  NormedAddCommGroup.induced _ _ (cornerToVn partitionFunction traceFolds X Y).toAddMonoidHom
    (cornerToVn_injective partitionFunction traceFolds X Y)

instance supportedNormedSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    NormedSpace ℂ (supportedSubmodule partitionFunction traceFolds X Y) :=
  NormedSpace.induced ℂ _ _ (cornerToVn partitionFunction traceFolds X Y)

/-- Use the uniform structure induced by the uniform operator norm. -/
instance supportedUniformSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    UniformSpace (supportedSubmodule partitionFunction traceFolds X Y) :=
  (supportedNormedAddCommGroup partitionFunction traceFolds X Y).toMetricSpace.toPseudoMetricSpace.toUniformSpace

instance supportedTopologicalSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    TopologicalSpace (supportedSubmodule partitionFunction traceFolds X Y) :=
  (supportedUniformSpace partitionFunction traceFolds X Y).toTopologicalSpace

instance supportedBornology (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    Bornology (supportedSubmodule partitionFunction traceFolds X Y) :=
  (supportedNormedAddCommGroup partitionFunction traceFolds X Y).toMetricSpace.toPseudoMetricSpace.toBornology

/-- Expose the same structures through the category's hom notation. -/
instance imageHomNormedAddCommGroup (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    NormedAddCommGroup (X ⟶ Y) := supportedNormedAddCommGroup partitionFunction traceFolds X Y

instance imageHomNormedSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    NormedSpace ℂ (X ⟶ Y) := supportedNormedSpace partitionFunction traceFolds X Y

instance imageHomUniformSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    UniformSpace (X ⟶ Y) := supportedUniformSpace partitionFunction traceFolds X Y

instance imageHomTopologicalSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    TopologicalSpace (X ⟶ Y) := supportedTopologicalSpace partitionFunction traceFolds X Y

instance imageHomBornology (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    Bornology (X ⟶ Y) := supportedBornology partitionFunction traceFolds X Y

def cornerToVnIsometry (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    supportedSubmodule partitionFunction traceFolds X Y →ₗᵢ[ℂ] vNHom partitionFunction traceFolds X.obj
      Y.obj where
  toLinearMap := cornerToVn partitionFunction traceFolds X Y
  norm_map' _ := rfl

theorem supported_norm_eq_iSup {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    ‖f‖ = ⨆ A : Obj, ‖f.val A‖ := rfl

theorem supported_norm_apply_le {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y)
    (A : Obj) :
    ‖f.val A‖ ≤ ‖f‖ :=
  vN_norm_apply_le partitionFunction traceFolds (cornerToVn partitionFunction traceFolds X Y f) A

theorem supported_norm_le {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) {M : ℝ}
    (hM : ∀ A : Obj, ‖f.val A‖ ≤ M) : ‖f‖ ≤ M :=
  vN_norm_le partitionFunction traceFolds (cornerToVn partitionFunction traceFolds X Y f) hM

theorem supported_norm_le_iff {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) (M : ℝ) :
    ‖f‖ ≤ M ↔ ∀ A : Obj, ‖f.val A‖ ≤ M :=
  ⟨fun h A => (supported_norm_apply_le partitionFunction traceFolds f A).trans h,
    supported_norm_le partitionFunction traceFolds f⟩

/-- The image of the supported arrows consists exactly of the two support equations. -/
theorem range_cornerToVn (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    Set.range (cornerToVn partitionFunction traceFolds X Y) =
      {f : vNHom partitionFunction traceFolds X.obj Y.obj |
        (∀ A x, Y.projector A (f.val A x) = f.val A x) ∧
        (∀ A x, f.val A (X.projector A x) = f.val A x)} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    exact g.property.2
  · intro h
    exact ⟨⟨f.val, f.property, h⟩, rfl⟩

/-- Both support equations are closed in the uniform operator norm. -/
theorem isClosed_range_cornerToVn (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    IsClosed (Set.range (cornerToVn partitionFunction traceFolds X Y)) := by
  rw [range_cornerToVn partitionFunction traceFolds X Y]
  have heval (A : Obj) (x : bordisms.HSHom partitionFunction A X.obj) :
      Continuous (fun f : vNHom partitionFunction traceFolds X.obj Y.obj => f.val A x) :=
    ((lp.evalCLM ℂ
      (fun B : Obj => bordisms.HSHom partitionFunction B X.obj →L[ℂ] bordisms.HSHom partitionFunction B Y.obj)
      (⊤ : ENNReal) A).continuous.comp
      (vNToLpIsometry partitionFunction traceFolds X.obj Y.obj).continuous).clm_apply continuous_const
  change IsClosed
    ({f : vNHom partitionFunction traceFolds X.obj Y.obj |
      ∀ A x, Y.projector A (f.val A x) = f.val A x} ∩
    {f : vNHom partitionFunction traceFolds X.obj Y.obj |
      ∀ A x, f.val A (X.projector A x) = f.val A x})
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun x =>
      isClosed_eq ((Y.projector A).continuous.comp (heval A x)) (heval A x)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun x =>
      isClosed_eq (heval A (X.projector A x)) (heval A x)

/-- Supported hom spaces are Banach spaces for their uniform operator norm. -/
instance supportedCompleteSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    CompleteSpace (supportedSubmodule partitionFunction traceFolds X Y) := by
  apply (cornerToVnIsometry partitionFunction traceFolds X Y).isometry.isUniformInducing.completeSpace
  exact (isClosed_range_cornerToVn partitionFunction traceFolds X Y).isComplete

instance imageHomCompleteSpace (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    CompleteSpace (X ⟶ Y) := supportedCompleteSpace partitionFunction traceFolds X Y

theorem image_comp_norm_le {X Y V : ProjectorImage bordisms partitionFunction traceFolds}
    (f : X ⟶ Y) (g : Y ⟶ V) : ‖f ≫ g‖ ≤ ‖g‖ * ‖f‖ :=
  vNComp_norm_le partitionFunction traceFolds (cornerToVn partitionFunction traceFolds X Y f)
    (cornerToVn partitionFunction traceFolds Y V g)

@[simp]
theorem imageDagger_norm {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    ‖imageDagger partitionFunction traceFolds f‖ = ‖f‖ :=
  vNAdjoint_norm partitionFunction traceFolds (cornerToVn partitionFunction traceFolds X Y f)

/-- The rectangular C*-identity for supported projection-object arrows. -/
theorem image_cstar_identity {X Y : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y) :
    ‖f ≫ imageDagger partitionFunction traceFolds f‖ = ‖f‖ ^ 2 :=
  vN_cstar_identity partitionFunction traceFolds (cornerToVn partitionFunction traceFolds X Y f)

end Wormholes.TracePairingData
