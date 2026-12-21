module

public import Wormholes.BUCornerNorm

/-!
# The μ-sectors of 𝒞_BU (Definition 7.5)

We use the endomorphism characterization of a simple object μ.
The condition id_μ ≠ 0 excludes the zero object. Below we detect a
nonzero morphism by a vector on which it acts nontrivially.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- A μ-sector is a simple object of 𝒞_BU. Equivalently, End(μ) ≅ ℂ. -/
def IsSector (X : CBU.{w} bordisms partitionFunction traceFolds) : Prop :=
  (𝟙 X : X ⟶ X) ≠ 0 ∧ ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X

theorem nonzero_vector {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ (A : Obj) (x : X.ambient.overlapSpace A), X.projector.val A x = x ∧ f.val.val A x ≠ 0 := by
  by_contra! h
  apply hf
  apply hom_ext
  apply BUSum.arrow_ext
  intro A x
  have hfix : X.projector.val A (X.projector.val A x) = X.projector.val A x :=
    congrArg (fun q : X.ambient ⟶ X.ambient => q.val A x) X.idempotent
  have hs : f.val.val A (X.projector.val A x) = f.val.val A x :=
    congrArg (fun q : X.ambient ⟶ Y.ambient => q.val A x) f.property.1
  exact hs.symm.trans (h A _ hfix)

theorem IsSector.isometry_of_norm_eq (hx : IsSector X) (f : X ⟶ Y)
    (A : Obj) (x : X.ambient.overlapSpace A) (hfix : X.projector.val A x = x) (hne : x ≠ 0)
    (he : ‖f.val.val A x‖ = ‖x‖) : f ≫ dagger f = 𝟙 X := by
  obtain ⟨c, hc⟩ := hx.2 (f ≫ dagger f)
  have h : (f.val.val A).adjoint (f.val.val A x) = c • X.projector.val A x :=
    congrArg (fun u : X ⟶ X => u.val.val A x) hc
  rw [hfix] at h
  have hw := congrArg (inner ℂ x) h
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, he,
    inner_smul_right, inner_self_eq_norm_sq_to_K] at hw
  have hpos : (‖x‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have hc1 : c = 1 := mul_right_cancel₀ hpos (hw.symm.trans (one_mul _).symm)
  rw [hc, hc1, one_smul]

theorem IsSector.normalize (hx : IsSector X) {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • f) ≫ dagger (c • f) = 𝟙 X := by
  obtain ⟨A, x, hfix, hfx⟩ := nonzero_vector hf
  have hx0 : x ≠ 0 := fun h => hfx (by rw [h, map_zero])
  let d : ℂ := ↑(‖x‖ / ‖f.val.val A x‖)
  refine ⟨d, Complex.ofReal_ne_zero.mpr (div_ne_zero (norm_ne_zero_iff.mpr hx0)
    (norm_ne_zero_iff.mpr hfx)), hx.isometry_of_norm_eq _ A x hfix hx0 ?_⟩
  change ‖d • f.val.val A x‖ = ‖x‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfx)

theorem IsSector.unitary_of_nonzero (hx : IsSector X) (hy : IsSector Y)
    {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ u : X ⟶ Y, u ≫ dagger u = 𝟙 X ∧ dagger u ≫ u = 𝟙 Y := by
  obtain ⟨c,hc,hi⟩ := hx.normalize hf
  let u := c • f
  have hu : u ≠ 0 := smul_ne_zero hc hf
  refine ⟨u, hi, ?_⟩
  obtain ⟨a, ha⟩ := hy.2 (dagger u ≫ u)
  change u ≫ dagger u = 𝟙 X at hi
  have he := Category.assoc u (dagger u) u
  rw [hi, ha] at he
  have h : (1 : ℂ) • u = a • u := by simpa using he
  have h1 : (1 : ℂ) = a := smul_left_injective ℂ hu h
  rw [ha, ← h1, one_smul]

end Wormholes.TracePairingData.CBU
