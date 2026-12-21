module

public import Wormholes.Composition
public import Wormholes.KetUnitary
public import Wormholes.UniversalAtEmpty

/-!
# Euclidean evolution on the universal Hilbert spaces (§5.1)

Here (Z.kernel B).Hilbert is ℋ_B. The unitary `preparationUnitary`
identifies 𝒞_BU^HS(∅ → B) with ℋ_B using preparations M : ∅ ⟶ B.

The operator N̂ sends |M⟩ to |N ∘ M⟩ as in (5.4).
The fundamental trace inequality gives (5.5), so the operator is
well defined on the completion. We prove functoriality (5.6) and
show that a closed manifold acts on ℋ_∅ by ζ. These statements do
not require the disjoint union map (5.12) to be surjective.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe u v w r

variable {Closed : Type u} {Obj : Type v}
  [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {D : Wormholes.ReflectionData.{u,v,w} Closed Obj}
  {S : Wormholes.TracePairingData.{u,v,w,r} D}

/-- Preparations are bordisms from ∅. Endomorphisms of ∅ are
closed manifolds and their composition is disjoint union. -/
structure SpatialData (S : Wormholes.TracePairingData D) where
  empty : Obj
  prepare : ∀ A, S.Hom empty A ≃ D.Filling A
  pairing : ∀ {A} (f g : S.Hom empty A),
    D.overlap (prepare A f) (prepare A g) = S.tracePairing f g
  closed : S.Hom empty empty ≃ Closed
  closed_comp : ∀ f g : S.Hom empty empty,
    closed (S.comp f g) = closed f * closed g
  closed_gram : ∀ f g : S.Hom empty empty,
    S.tracePairing f g = star (closed f) * closed g
  unit_in : ∀ {A} (f : S.Hom A empty), S.comp (closed.symm 1) f = f
  unit_out : ∀ {A} (g : S.Hom empty A), S.comp g (closed.symm 1) = g

namespace SpatialData

variable (R : SpatialData S) (Z : Wormholes.PartitionFunction D)
  (traceFolds : S.TraceFolds) {A B C : Obj}

/-- The empty closed bordism is a left unit on every completed hom space
whose outgoing boundary is empty. No unit at a nonempty boundary is assumed. -/
theorem unit_left (x : S.HSHom Z A R.empty) :
    compose Z traceFolds A R.empty R.empty (S.ket Z (R.closed.symm 1)) x = x := by
  have h : compose Z traceFolds A R.empty R.empty (S.ket Z (R.closed.symm 1)) =
      ContinuousLinearMap.id ℂ (S.HSHom Z A R.empty) := by
    apply ContinuousLinearMap.ext_on (S.homKernel Z A R.empty).dense_span_ket
    rintro _ ⟨f, rfl⟩
    simp only [compose_ket, R.unit_in, ContinuousLinearMap.id_apply]
  exact congrArg (fun T : S.HSHom Z A R.empty →L[ℂ] S.HSHom Z A R.empty => T x) h

/-- The empty closed bordism is a right unit on every completed hom space
whose incoming boundary is empty. -/
theorem unit_right (x : S.HSHom Z R.empty A) :
    compose Z traceFolds R.empty R.empty A x (S.ket Z (R.closed.symm 1)) = x := by
  have h : (compose Z traceFolds R.empty R.empty A).flip (S.ket Z (R.closed.symm 1)) =
      ContinuousLinearMap.id ℂ (S.HSHom Z R.empty A) := by
    apply ContinuousLinearMap.ext_on (S.homKernel Z R.empty A).dense_span_ket
    rintro _ ⟨g, rfl⟩
    change compose Z traceFolds R.empty R.empty A (S.ket Z g) (S.ket Z (R.closed.symm 1)) =
      S.ket Z g
    rw [compose_ket, R.unit_out]
  exact congrArg (fun T : S.HSHom Z R.empty A →L[ℂ] S.HSHom Z R.empty A => T x) h

/-- The geometric state prepared after composing a bordism with a filling. -/
def actFilling (f : S.Hom A B) (M : D.Filling A) : D.Filling B :=
  R.prepare B (S.comp f ((R.prepare A).symm M))

omit [TopologicalSpace Closed] in
@[simp]
theorem actFilling_prepare (f : S.Hom A B) (g : S.Hom R.empty A) :
    R.actFilling f (R.prepare A g) = R.prepare B (S.comp f g) := by
  simp only [actFilling, Equiv.symm_apply_apply]

omit [TopologicalSpace Closed] in
theorem actFilling_comp (g : S.Hom B C) (f : S.Hom A B) (M : D.Filling A) :
    R.actFilling (S.comp g f) M = R.actFilling g (R.actFilling f M) := by
  simp only [actFilling, Equiv.symm_apply_apply, S.assoc]

omit [TopologicalSpace Closed] in
theorem overlap_eq_gram (M N : D.Filling A) :
    D.overlap M N = S.tracePairing ((R.prepare A).symm M) ((R.prepare A).symm N) := by
  rw [← R.pairing]
  simp only [Equiv.apply_symm_apply]

/-- The hom-space kernel agrees with the preparation kernel after geometric relabeling. -/
theorem homKernel_value_prepare (f g : S.Hom R.empty A) :
    (S.homKernel Z R.empty A).value f g =
      (Z.kernel A).value (R.prepare A f) (R.prepare A g) := by
  rw [S.homKernel_value, Z.kernel_value, R.pairing]

/-- Canonical unitary from the completed hom space out of the empty object
to the Hilbert space assigned to the spatial boundary. -/
def preparationUnitary (A : Obj) :
    S.HSHom Z R.empty A ≃ₗᵢ[ℂ] (Z.kernel A).Hilbert :=
  (S.homKernel Z R.empty A).relabelUnitary (Z.kernel A) (R.prepare A)
    (R.prepare A).surjective (R.homKernel_value_prepare Z)

@[simp]
theorem preparationUnitary_ket (f : S.Hom R.empty A) :
    R.preparationUnitary Z A (S.ket Z f) = (Z.kernel A).ket (R.prepare A f) :=
  (S.homKernel Z R.empty A).relabelUnitary_ket (Z.kernel A) (R.prepare A)
    (R.prepare A).surjective (R.homKernel_value_prepare Z) f

@[simp]
theorem preparationUnitary_symm_ket (M : D.Filling A) :
    (R.preparationUnitary Z A).symm ((Z.kernel A).ket M) =
      S.ket Z ((R.prepare A).symm M) := by
  apply (R.preparationUnitary Z A).injective
  simp only [LinearIsometryEquiv.apply_symm_apply, R.preparationUnitary_ket,
    Equiv.apply_symm_apply]

/-- The Euclidean evolution operator N̂ on the universal Hilbert
spaces. Its value on manifold states is `action_ket`. -/
def action (f : S.Hom A B) : (Z.kernel A).Hilbert →L[ℂ] (Z.kernel B).Hilbert :=
  (R.preparationUnitary Z B).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((compose Z traceFolds R.empty A B (S.ket Z f)).comp
      (R.preparationUnitary Z A).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem action_apply (f : S.Hom A B) (x : (Z.kernel A).Hilbert) :
    R.action Z traceFolds f x = R.preparationUnitary Z B
      (compose Z traceFolds R.empty A B (S.ket Z f) ((R.preparationUnitary Z A).symm x)) := rfl

/-- The operator acts on an individual preparation by geometric gluing. -/
@[simp]
theorem action_ket (f : S.Hom A B) (M : D.Filling A) :
    R.action Z traceFolds f ((Z.kernel A).ket M) = (Z.kernel B).ket (R.actFilling f M) := by
  rw [R.action_apply, R.preparationUnitary_symm_ket, compose_ket,
    R.preparationUnitary_ket]
  rfl

@[simp]
theorem action_prepared_ket (f : S.Hom A B) (g : S.Hom R.empty A) :
    R.action Z traceFolds f ((Z.kernel A).ket (R.prepare A g)) =
      (Z.kernel B).ket (R.prepare B (S.comp f g)) := by
  rw [R.action_ket, R.actFilling_prepare]

/-- Functoriality on universal Hilbert spaces follows from associativity of gluing bordisms. -/
theorem action_comp (g : S.Hom B C) (f : S.Hom A B) :
    R.action Z traceFolds (S.comp g f) = (R.action Z traceFolds g).comp (R.action Z traceFolds f) := by
  apply ContinuousLinearMap.ext_on (Z.kernel A).dense_span_ket
  rintro _ ⟨M, rfl⟩
  simp only [ContinuousLinearMap.comp_apply, R.action_ket, R.actFilling_comp]

/-- The action operator is determined by its effect on the dense preparation family. -/
theorem action_unique (f : S.Hom A B)
    (T : (Z.kernel A).Hilbert →L[ℂ] (Z.kernel B).Hilbert)
    (hT : ∀ M, T ((Z.kernel A).ket M) = (Z.kernel B).ket (R.actFilling f M)) :
    T = R.action Z traceFolds f := by
  apply ContinuousLinearMap.ext_on (Z.kernel A).dense_span_ket
  rintro _ ⟨M, rfl⟩
  exact (hT M).trans (R.action_ket Z traceFolds f M).symm

/-- The original trace estimate is retained after unitary transport. -/
theorem action_norm_le (f : S.Hom A B) : ‖R.action Z traceFolds f‖ ≤ ‖S.ket Z f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [R.action_apply, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using
    compose_bound Z traceFolds (S.ket Z f) ((R.preparationUnitary Z A).symm x)

omit [TopologicalSpace Closed] in
/-- For empty-boundary fillings, composition with a closed bordism is a scalar spectator
at the level of all geometric overlaps. -/
theorem closed_overlap (f : S.Hom R.empty R.empty) (M Q : D.Filling R.empty) :
    D.overlap Q (R.actFilling f M) = D.overlap Q M * R.closed f := by
  rw [R.overlap_eq_gram, R.overlap_eq_gram]
  simp only [actFilling, Equiv.symm_apply_apply, R.closed_gram, R.closed_comp]
  ac_rfl

/-- Closed bordisms act on the universal empty-boundary space by their partition functions. -/
theorem action_closed (f : S.Hom R.empty R.empty) :
    R.action Z traceFolds f = Z.ζ (R.closed f) •
      ContinuousLinearMap.id ℂ (Z.kernel R.empty).Hilbert := by
  apply ContinuousLinearMap.ext_on (Z.kernel R.empty).dense_span_ket
  rintro _ ⟨M, rfl⟩
  simp only [R.action_ket, smul_apply, ContinuousLinearMap.id_apply]
  exact Z.ket_spectator R.empty M (R.actFilling f M) (R.closed f)
    (fun Q => R.closed_overlap f M Q)

/-- The operator associated to a given closed-manifold label is scalar multiplication. -/
theorem action_closed_label (M : Closed) :
    R.action Z traceFolds (R.closed.symm M) = Z.ζ M •
      ContinuousLinearMap.id ℂ (Z.kernel R.empty).Hilbert := by
  simpa only [Equiv.apply_symm_apply] using R.action_closed Z traceFolds (R.closed.symm M)

end SpatialData

end Wormholes.TracePairingData
