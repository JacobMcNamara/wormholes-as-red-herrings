module

public import Wormholes.EuclideanEvolution

/-!
# The image of the universal Hilbert space

For two families of Hilbert spaces and Euclidean evolution operators
with partition function ζ, match M̂(1) in the first with M̂(1) in the
second. This determines a unique natural unitary between their closed
spans. Each closed span is canonically isometric to ℋ_B.

Theorem 1.1(b) concerns the full Hilbert spaces ℋ̃_B and requires
compatibility with the tensor product. That proof is separate.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h k

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  (evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders) (evolution₂ :
    EuclideanEvolution.{k} spatial partitionFunction cylinders) {A B C : Obj}

/-- The closed span in ℋ̃_B of the vectors M̂(1) for M : ∅ → B. -/
abbrev Prepared (B : Obj) : Submodule ℂ (evolution₁.stateSpace B) := preparedSubspace (evolution₁.prepare B)

/-- The state M̂(1) as a vector in this closed span. -/
def preparedKet (B : Obj) (M : reflection.Filling B) : evolution₁.Prepared B :=
  ⟨evolution₁.prepare B M, (Submodule.span ℂ (Set.range (evolution₁.prepare B))).le_topologicalClosure
    (Submodule.subset_span ⟨M, rfl⟩)⟩

@[simp]
theorem coe_preparedKet (B : Obj) (M : reflection.Filling B) :
    (evolution₁.preparedKet B M : evolution₁.stateSpace B) = evolution₁.prepare B M := rfl

/-- The unitary from ℋ_B onto the image of the inclusion ℋ_B → ℋ̃_B. -/
def preparedUnitary (B : Obj) : (partitionFunction.kernel B).Hilbert ≃ₗᵢ[ℂ] evolution₁.Prepared B :=
  (evolution₁.inclusion B).equivRange.trans
    (LinearIsometryEquiv.ofEq _ _ (evolution₁.inclusion_range B))

@[simp]
theorem coe_preparedUnitary (B : Obj) (x : (partitionFunction.kernel B).Hilbert) :
    (evolution₁.preparedUnitary B x : evolution₁.stateSpace B) = evolution₁.inclusion B x := rfl

@[simp]
theorem preparedUnitary_ket (B : Obj) (M : reflection.Filling B) :
    evolution₁.preparedUnitary B ((partitionFunction.kernel B).ket M) = evolution₁.preparedKet B M := by
  apply Subtype.ext
  exact evolution₁.inclusion_ket B M

@[simp]
theorem preparedUnitary_symm_ket (B : Obj) (M : reflection.Filling B) :
    (evolution₁.preparedUnitary B).symm (evolution₁.preparedKet B M) = (partitionFunction.kernel B).ket M := by
  rw [← evolution₁.preparedUnitary_ket, LinearIsometryEquiv.symm_apply_apply]

/-- The unitary between prepared subspaces obtained through their common universal space. -/
def preparedEquiv (B : Obj) : evolution₁.Prepared B ≃ₗᵢ[ℂ] evolution₂.Prepared B :=
  (evolution₁.preparedUnitary B).symm.trans (evolution₂.preparedUnitary B)

@[simp]
theorem preparedEquiv_ket (B : Obj) (M : reflection.Filling B) :
    evolution₁.preparedEquiv evolution₂ B (evolution₁.preparedKet B M) = evolution₂.preparedKet B M := by
  simp only [preparedEquiv, LinearIsometryEquiv.trans_apply,
    evolution₁.preparedUnitary_symm_ket, evolution₂.preparedUnitary_ket]

/-- Every unitary carrying corresponding prepared states to each other agrees with
the canonical equivalence on the entire closed prepared subspaces. -/
theorem preparedEquiv_unique (B : Obj) (U : evolution₁.Prepared B ≃ₗᵢ[ℂ] evolution₂.Prepared B)
    (hU : ∀ M, U (evolution₁.preparedKet B M) = evolution₂.preparedKet B M) :
    U = evolution₁.preparedEquiv evolution₂ B := by
  have he : U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (evolution₁.preparedUnitary B).toContinuousLinearEquiv.toContinuousLinearMap =
      (evolution₁.preparedEquiv evolution₂ B).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (evolution₁.preparedUnitary B).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (partitionFunction.kernel B).dense_span_ket
    rintro _ ⟨M, rfl⟩
    change U (evolution₁.preparedUnitary B ((partitionFunction.kernel B).ket M)) =
      evolution₁.preparedEquiv evolution₂ B (evolution₁.preparedUnitary B ((partitionFunction.kernel B).ket M))
    rw [evolution₁.preparedUnitary_ket, hU, evolution₁.preparedEquiv_ket]
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := (evolution₁.preparedUnitary B).surjective x
  exact DFunLike.congr_fun he y

/-- The states M̂(1) determine the unitary between the two closed spans. -/
theorem existsUnique_preparedEquiv (B : Obj) :
    ∃! U : evolution₁.Prepared B ≃ₗᵢ[ℂ] evolution₂.Prepared B,
      ∀ M, U (evolution₁.preparedKet B M) = evolution₂.preparedKet B M :=
  ⟨evolution₁.preparedEquiv evolution₂ B, evolution₁.preparedEquiv_ket evolution₂ B,
    evolution₁.preparedEquiv_unique evolution₂ B⟩

/-- The Euclidean evolution operators preserve these closed spans by functoriality. -/
theorem op_mem_prepared (f : bordisms.Hom A B) (x : evolution₁.stateSpace A) (hx : x ∈ evolution₁.Prepared A) :
    evolution₁.op f x ∈ evolution₁.Prepared B := by
  let T := (evolution₁.Prepared B).comap (evolution₁.op f).toLinearMap
  have hspan : Submodule.span ℂ (Set.range (evolution₁.prepare A)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, rfl⟩
    change evolution₁.op f (evolution₁.prepare A M) ∈ evolution₁.Prepared B
    rw [evolution₁.op_prepare]
    exact (evolution₁.preparedKet B (spatial.actFilling f M)).property
  have hclosed : IsClosed (T : Set (evolution₁.stateSpace A)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (evolution₁.op f).continuous
  exact ((Submodule.span ℂ (Set.range (evolution₁.prepare A))).topologicalClosure_minimal
    hspan hclosed) hx

/-- The restriction of N̂ to the image of ℋ_A, with values in the image of ℋ_B. -/
def preparedOp (f : bordisms.Hom A B) : evolution₁.Prepared A →L[ℂ] evolution₁.Prepared B :=
  (evolution₁.op f).restrict (evolution₁.op_mem_prepared f)

@[simp]
theorem coe_preparedOp (f : bordisms.Hom A B) (x : evolution₁.Prepared A) :
    (evolution₁.preparedOp f x : evolution₁.stateSpace B) = evolution₁.op f (x : evolution₁.stateSpace A) := rfl

@[simp]
theorem preparedOp_ket (f : bordisms.Hom A B) (M : reflection.Filling A) :
    evolution₁.preparedOp f (evolution₁.preparedKet A M) = evolution₁.preparedKet B (spatial.actFilling f
      M) := by
  apply Subtype.ext
  exact evolution₁.op_prepare f M

/-- Restriction preserves the functorial composition law. -/
theorem preparedOp_comp (g : bordisms.Hom B C) (f : bordisms.Hom A B) :
    evolution₁.preparedOp (bordisms.comp g f) = (evolution₁.preparedOp g).comp (evolution₁.preparedOp f) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (evolution₁.comp g f) (x : evolution₁.stateSpace A)

/-- The canonical identification with the universal space respects its evolution.
This is the previously proved inclusion naturality with its codomain restricted. -/
theorem preparedUnitary_natural (traceFolds : bordisms.TraceFolds) (f : bordisms.Hom A B) :
    (evolution₁.preparedOp f).comp
      (evolution₁.preparedUnitary A).toContinuousLinearEquiv.toContinuousLinearMap =
      (evolution₁.preparedUnitary B).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (spatial.action partitionFunction traceFolds f) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (evolution₁.inclusion_natural traceFolds f) x

/-- The unitary family between the two prepared subrepresentations intertwines
all their restricted evolution operators. -/
theorem preparedEquiv_natural (f : bordisms.Hom A B) :
    (evolution₁.preparedEquiv evolution₂ B).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (evolution₁.preparedOp f) =
      (evolution₂.preparedOp f).comp
        (evolution₁.preparedEquiv evolution₂ A).toContinuousLinearEquiv.toContinuousLinearMap := by
  have he :
      ((evolution₁.preparedEquiv evolution₂ B).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (evolution₁.preparedOp f)).comp
          (evolution₁.preparedUnitary A).toContinuousLinearEquiv.toContinuousLinearMap =
      ((evolution₂.preparedOp f).comp
        (evolution₁.preparedEquiv evolution₂ A).toContinuousLinearEquiv.toContinuousLinearMap).comp
          (evolution₁.preparedUnitary A).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (partitionFunction.kernel A).dense_span_ket
    rintro _ ⟨M, rfl⟩
    change evolution₁.preparedEquiv evolution₂ B
        (evolution₁.preparedOp f (evolution₁.preparedUnitary A ((partitionFunction.kernel A).ket M))) =
      evolution₂.preparedOp f
        (evolution₁.preparedEquiv evolution₂ A (evolution₁.preparedUnitary A ((partitionFunction.kernel
          A).ket M)))
    simp only [evolution₁.preparedUnitary_ket, evolution₁.preparedOp_ket, evolution₁.preparedEquiv_ket,
      evolution₂.preparedOp_ket]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (evolution₁.preparedUnitary A).surjective x
  exact DFunLike.congr_fun he y

/-- Intertwining stated directly in the second ambient Hilbert space, using the
subtype coercions from the actual prepared subspaces. -/
theorem preparedEquiv_intertwines (f : bordisms.Hom A B) (x : evolution₁.Prepared A) :
    (evolution₁.preparedEquiv evolution₂ B (evolution₁.preparedOp f x) : evolution₂.stateSpace B) =
      evolution₂.op f (evolution₁.preparedEquiv evolution₂ A x : evolution₂.stateSpace A) := by
  exact congrArg (fun y : evolution₂.Prepared B => (y : evolution₂.stateSpace B))
    (DFunLike.congr_fun (evolution₁.preparedEquiv_natural evolution₂ f) x)

/-- The unitaries between the closed spans form the unique natural family
that identifies the two states M̂(1) for every M. -/
theorem existsUnique_preparedNaturalEquiv :
    ∃! U : ∀ B, evolution₁.Prepared B ≃ₗᵢ[ℂ] evolution₂.Prepared B,
      (∀ B M, U B (evolution₁.preparedKet B M) = evolution₂.preparedKet B M) ∧
      (∀ {A B} (f : bordisms.Hom A B),
        (U B).toContinuousLinearEquiv.toContinuousLinearMap.comp (evolution₁.preparedOp f) =
          (evolution₂.preparedOp f).comp (U A).toContinuousLinearEquiv.toContinuousLinearMap) := by
  refine ⟨evolution₁.preparedEquiv evolution₂, ⟨evolution₁.preparedEquiv_ket evolution₂, ?_⟩, ?_⟩
  · intro A B f
    exact evolution₁.preparedEquiv_natural evolution₂ f
  · intro U hU
    funext B
    exact evolution₁.preparedEquiv_unique evolution₂ B (U B) (hU.1 B)

end Wormholes.TracePairingData.EuclideanEvolution
