module
public import Wormholes.SimpleCorners
public import Wormholes.ProjectorImage

/-!
# Schur’s lemma for images of minimal projectors

If P ∈ 𝒜_B is minimal, every endomorphism of im(P) is scalar.
Between images of two minimal projectors, any nonzero morphism
spans the morphism space. After W*-Cauchy completion these
images give the μ-sectors of Definition 7.5.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : ProjectorImage bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)


namespace ProjectorImage

/-- For the presentation X = im(P), this means that P is minimal
in 𝒜_B. We prove that X is simple in 𝒞_BU in `CBU.sector_of_minimal`. -/
def IsMinimal (X : ProjectorImage bordisms partitionFunction traceFolds) : Prop :=
  MinimalProjector partitionFunction traceFolds X.projector

include cylinders in
theorem scalar_end (hx : X.IsMinimal) (f : X ⟶ X) : ∃ c : ℂ, f = c • 𝟙 X := by
  obtain ⟨c, hc⟩ := minimal_corner_scalar partitionFunction traceFolds cylinders hx (leftFamily₂ :=
    f.val) f.property.1 f.property.2
  exact ⟨c, Subtype.ext hc⟩

theorem dagger_comp_ne_zero {f : X ⟶ Y} (hf : f ≠ 0) :
    imageDagger partitionFunction traceFolds f ≫ f ≠ 0 := by
  intro h
  apply hf
  apply Subtype.ext
  funext A
  have ha : (f.val A).comp (f.val A).adjoint = 0 :=
    congrArg (fun g : Y ⟶ Y => g.val A) h
  have he : (f.val A).adjoint = 0 := ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.mp
    (by rw [ContinuousLinearMap.adjoint_adjoint, ha])
  change f.val A = 0
  exact ContinuousLinearMap.adjoint.injective (by rw [map_zero]; exact he)

include cylinders in
theorem schur (hx : X.IsMinimal) (hy : Y.IsMinimal) {f : X ⟶ Y} (hf : f ≠ 0) (g : X ⟶ Y) :
    ∃ c : ℂ, g = c • f := by
  obtain ⟨a, ha⟩ := scalar_end cylinders hy (imageDagger partitionFunction traceFolds f ≫ f)
  obtain ⟨b, hb⟩ := scalar_end cylinders hx (g ≫ imageDagger partitionFunction traceFolds f)
  have hne : a ≠ 0 := by
    intro h
    rw [h, zero_smul] at ha
    exact dagger_comp_ne_zero hf ha
  have he : a • g = b • f := by
    have hh := Category.assoc g (imageDagger partitionFunction traceFolds f) f
    rw [hb, ha] at hh
    simpa using hh.symm
  exact ⟨a⁻¹ * b, by rw [mul_smul, ← he, inv_smul_smul₀ hne]⟩

include cylinders in
theorem sector_hom_finite (hx : X.IsMinimal) (hy : Y.IsMinimal) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  by_cases h : ∀ f : X ⟶ Y, f = 0
  · let _ : Subsingleton (X ⟶ Y) := ⟨fun f g => (h f).trans (h g).symm⟩
    infer_instance
  push Not at h
  obtain ⟨f, hf⟩ := h
  apply FiniteDimensional.of_surjective (LinearMap.toSpanSingleton ℂ _ f)
  intro g
  obtain ⟨c, hc⟩ := schur cylinders hx hy hf g
  exact ⟨c, hc.symm⟩

end ProjectorImage
end Wormholes.TracePairingData
