module
public import Wormholes.SectorUnitary
public import Wormholes.QFTOnImages

/-!
# Comparing the inner products in two QFTs

For X = im(P), f ∶ X → B and x ∈ 𝒵(X), the vector 𝒵(f)x lies in
ℋ̃_B. If the X range over representatives μ of the sectors, these
are the elementary vectors of (9.10). We prove that their inner
products agree after identifying the two copies of 𝒵(μ) by unitaries.
Compatibility with the tensorators (9.12) is imposed later.
-/
@[expose] public noncomputable section
open CategoryTheory
namespace Wormholes.TracePairingData.EuclideanEvolution

universe h h' b b' e e'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders} {evolution₂ :
    EuclideanEvolution.{h'} spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
  (K : ∀ A B, HomKetData.{h,b,e} evolution₁ A B)
  (J : ∀ A B, HomKetData.{h',b',e'} evolution₂ A B)
  {I : Type*} (W : I → ProjectorImage bordisms partitionFunction traceFolds)


/-- The index i, a morphism f ∶ im(Pᵢ) → A and a vector in 𝒵(im(Pᵢ)). -/
abbrev ImageVectorData (A : Obj) :=
  Σ i, (W i ⟶ identityProjector partitionFunction traceFolds A) × imageHilbert K (W i)

/-- Apply 𝒵(f) to that vector to obtain a vector of ℋ̃_A. -/
def imageVector (A : Obj) (v : ImageVectorData K W A) : evolution₁.stateSpace A :=
  imageOfIdentityUnitary traceFolds K A (imageAction K v.2.1 v.2.2)

variable (η : ∀ i, imageHilbert K (W i) ≃ₗᵢ[ℂ] imageHilbert J (W i))

def mapImageVectorData (A : Obj) : ImageVectorData K W A ≃ ImageVectorData J W A where
  toFun v := ⟨v.1, v.2.1, η v.1 v.2.2⟩
  invFun v := ⟨v.1, v.2.1, (η v.1).symm v.2.2⟩
  left_inv v := by simp
  right_inv v := by simp

theorem inner_imageVector (A : Obj) {i j : I}
    (f : W i ⟶ identityProjector partitionFunction traceFolds A) (g : W j ⟶
      identityProjector partitionFunction traceFolds A)
    (x : imageHilbert K (W i)) (y : imageHilbert K (W j)) :
    inner ℂ (imageVector K W A ⟨i, f, x⟩) (imageVector K W A ⟨j, g, y⟩) =
      inner ℂ x (imageAction K (g ≫ imageDagger partitionFunction traceFolds f) y) := by
  simp only [imageVector, LinearIsometryEquiv.inner_map_map,
    ← ContinuousLinearMap.adjoint_inner_right, imageAction_comp, imageAction_dagger,
    ContinuousLinearMap.comp_apply]

theorem imageAction_zero (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    imageAction K (0 : X ⟶ Y) = 0 :=
  (imageActionLinear K X Y).map_zero

theorem sector_gram (hminimal : ∀ i, (W i).IsMinimal)
    (hsep : ∀ i j, i ≠ j → ∀ f : W i ⟶ W j, f = 0)
    (A : Obj) (v w : ImageVectorData K W A) :
    inner ℂ (imageVector K W A v) (imageVector K W A w) =
      inner ℂ (imageVector J W A (mapImageVectorData K J W η A v))
        (imageVector J W A (mapImageVectorData K J W η A w)) := by
  obtain ⟨i, f, x⟩ := v
  obtain ⟨j, g, y⟩ := w
  change _ = inner ℂ (imageVector J W A ⟨i, f, η i x⟩) (imageVector J W A ⟨j, g, η j y⟩)
  rw [inner_imageVector, inner_imageVector]
  by_cases he : j = i
  · subst j
    obtain ⟨c, hc⟩ := ProjectorImage.scalar_end cylinders (hminimal i)
      (g ≫ imageDagger partitionFunction traceFolds f)
    rw [hc, imageAction_smul, imageAction_smul, imageAction_id,
      imageAction_id, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, inner_smul_right, inner_smul_right,
      LinearIsometryEquiv.inner_map_map]
  · rw [hsep j i he (g ≫ imageDagger partitionFunction traceFolds f), imageAction_zero, imageAction_zero]
    simp

theorem imageVector_natural {A B : Obj} {leftFamily : bordisms.LeftFamily partitionFunction A B}
    (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (v : ImageVectorData K W A) :
    lift K hT (imageVector K W A v) =
      imageVector K W B ⟨v.1, v.2.1 ≫
        (intoIdempotentCompletion partitionFunction traceFolds).map (X := ⟨A⟩) (Y := ⟨B⟩) ⟨leftFamily,hT⟩,
          v.2.2⟩ := by
  let g : identityProjector partitionFunction traceFolds A ⟶ identityProjector partitionFunction traceFolds B :=
    (intoIdempotentCompletion partitionFunction traceFolds).map (X := ⟨A⟩) (Y := ⟨B⟩) ⟨leftFamily,hT⟩
  calc
    _ = imageOfIdentityUnitary traceFolds K B (imageAction K g (imageAction K v.2.1 v.2.2)) :=
      (imageOfIdentityUnitary_naturality traceFolds K (A := ⟨A⟩) (B := ⟨B⟩) ⟨leftFamily, hT⟩
        (imageAction K v.2.1 v.2.2)).symm
    _ = _ := congrArg (imageOfIdentityUnitary traceFolds K B)
      (DFunLike.congr_fun (imageAction_comp K v.2.1 g).symm v.2.2)

end Wormholes.TracePairingData.EuclideanEvolution
