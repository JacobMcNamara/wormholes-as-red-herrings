module
public import Wormholes.Schur

/-!
# When do minimal projectors represent the same μ-sector?

A nonzero morphism between their images is a scalar multiple of a
unitary isomorphism. Hence these two images are isomorphic exactly
when there is a nonzero morphism between them.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : ProjectorImage bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)


namespace ProjectorImage

theorem nonzero_coordinate {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ (A : Obj) (x : bordisms.HSHom partitionFunction A X.obj), X.projector A x = x ∧ f.val A x ≠ 0 := by
  by_contra! h
  apply hf
  apply Subtype.ext
  funext A
  ext x
  have hx := h A (X.projector A x) (X.isProjector.idem A x)
  rw [f.property.2.2] at hx
  exact hx

include cylinders in
theorem isometry_of_norm_eq (hx : X.IsMinimal) {f : X ⟶ Y}
    (A : Obj) (x : bordisms.HSHom partitionFunction A X.obj) (hfix : X.projector A x = x)
    (hne : x ≠ 0) (he : ‖f.val A x‖ = ‖x‖) :
    f ≫ imageDagger partitionFunction traceFolds f = 𝟙 X := by
  obtain ⟨c, hc⟩ := scalar_end cylinders hx (f ≫ imageDagger partitionFunction traceFolds f)
  have h : (f.val A).adjoint (f.val A x) = c • X.projector A x :=
    congrArg (fun u : X ⟶ X => u.val A x) hc
  rw [hfix] at h
  have hw := congrArg (inner ℂ x) h
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, he,
    inner_smul_right, inner_self_eq_norm_sq_to_K] at hw
  have hpos : (‖x‖ : ℂ) ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have hc1 : c = 1 := mul_right_cancel₀ hpos (hw.symm.trans (one_mul _).symm)
  rw [hc, hc1, one_smul]

include cylinders in
theorem coisometry_of_isometry (hy : Y.IsMinimal) {f : X ⟶ Y} (hf : f ≠ 0)
    (hi : f ≫ imageDagger partitionFunction traceFolds f = 𝟙 X) :
    imageDagger partitionFunction traceFolds f ≫ f = 𝟙 Y := by
  obtain ⟨c, hc⟩ := scalar_end cylinders hy (imageDagger partitionFunction traceFolds f ≫ f)
  have h := Category.assoc f (imageDagger partitionFunction traceFolds f) f
  rw [hi, hc] at h
  have h' : (1 : ℂ) • f = c • f := by simpa using h
  have he : (1 : ℂ) = c := smul_left_injective ℂ hf h'
  rw [hc, ← he, one_smul]

include cylinders in
theorem unitary_of_nonzero (hx : X.IsMinimal) (hy : Y.IsMinimal)
    {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ u : X ⟶ Y, u ≫ imageDagger partitionFunction traceFolds u = 𝟙 X ∧
      imageDagger partitionFunction traceFolds u ≫ u = 𝟙 Y := by
  obtain ⟨A, x, hfix, hfx⟩ := nonzero_coordinate hf
  have hx0 : x ≠ 0 := fun h => hfx (by rw [h, map_zero])
  let d : ℂ := ↑(‖x‖ / ‖f.val A x‖)
  let u : X ⟶ Y := d • f
  have he : ‖u.val A x‖ = ‖x‖ := by
    change ‖d • f.val A x‖ = ‖x‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hfx)
  have hu : u ≠ 0 := by
    intro h
    have hz : u.val A x = 0 := congrArg (fun g : X ⟶ Y => g.val A x) h
    rw [hz, norm_zero] at he
    exact (norm_ne_zero_iff.mpr hx0) he.symm
  have hi := isometry_of_norm_eq cylinders hx A x hfix hx0 he
  exact ⟨u, hi, coisometry_of_isometry cylinders hy hu hi⟩

include cylinders in
theorem unitary_iso_of_nonzero (hx : X.IsMinimal) (hy : Y.IsMinimal)
    {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ e : X ≅ Y, e.inv = imageDagger partitionFunction traceFolds e.hom := by
  obtain ⟨u, hu, hv⟩ := unitary_of_nonzero cylinders hx hy hf
  exact ⟨⟨u, imageDagger partitionFunction traceFolds u, hu, hv⟩, rfl⟩

end ProjectorImage
end Wormholes.TracePairingData
