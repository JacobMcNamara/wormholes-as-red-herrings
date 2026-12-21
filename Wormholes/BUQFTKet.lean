module

public import Wormholes.BUQFTTensor

/-!
# Kets for a 𝒟-valued QFT

Apply 𝒵 to the ket bordism |N⟩_Bord of (3.31). The pairing of
such kets is the scalar in (3.32)–(3.33) times the identity of
𝒵(∅). Extend to finite sums of bordisms by sesquilinearity.
This computes the norm of 𝒵(|𝒪⟩_Bord) in terms of ζ.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}

/-- For 𝒪 = ∑ᵢ cᵢ Nᵢ, the morphism ∑ᵢ cᵢ 𝒵(|Nᵢ⟩_Bord) from 𝒵(∅) to 𝒵(B ⊔ Ā). -/
def ketOfSum (𝒵 : BordismDaggerFunctor bordisms C) (kets : KetBordisms spatial disjointUnion cylinders)
    (A B : Obj) :
    (bordisms.Hom A B →₀ ℂ) →ₗ[ℂ] (𝒵.obj spatial.empty ⟶ 𝒵.obj (disjointUnion.obj B (kets.bar A))) :=
  Finsupp.linearCombination ℂ fun f => 𝒵.map (kets.ketBordism A B f)

namespace TensorProductData

variable (T : 𝒵.TensorProductData boundaryOps partitionFunction) {A B X Y V W : Obj}

local notation "adj" => TauCeti.dagger

include T in
theorem tracePairing_ketBordism (f g : bordisms.Hom A B) :
    𝒵.map (kets.ketBordism A B g) ≫ adj (𝒵.map (kets.ketBordism A B f)) =
      inner ℂ (bordisms.ket partitionFunction f) (bordisms.ket partitionFunction g) • 𝟙
        (𝒵.obj spatial.empty) := by
  rw [← 𝒵.adjoint, ← 𝒵.comp, T.scalar, bordisms.overlap, ← kets.tracePairing_ketBordism f g,
    TracePairingData.tracePairing,
    zeta_trace_empty spatial partitionFunction]

variable [DaggerPreadditive C] [DaggerLinear ℂ C]

include T in
theorem inner_ketOfSum (c d : bordisms.Hom A B →₀ ℂ) :
    𝒵.ketOfSum kets A B d ≫ adj (𝒵.ketOfSum kets A B c) =
      inner ℂ ((bordisms.homKernel partitionFunction A B).embed c) ((bordisms.homKernel partitionFunction A
        B).embed d) •
        𝟙 (𝒵.obj spatial.empty) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, dagger_add, Preadditive.comp_add, ha, hb, map_add, inner_add_left, add_smul]
  | single f a =>
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add b c hb hc =>
      rw [map_add, Preadditive.add_comp, hb, hc, map_add, inner_add_right, add_smul]
    | single g b =>
      simp only [ketOfSum, Finsupp.linearCombination_single, dagger_smul, Linear.smul_comp,
        Linear.comp_smul, T.tracePairing_ketBordism, PositiveKernel.embed_single, inner_smul_left,
          inner_smul_right,
        smul_smul, ket, starRingEnd_apply]
      ring_nf

variable [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

open scoped WStar.HomNorm

include T in
theorem norm_ketOfSum (c : bordisms.Hom A B →₀ ℂ) :
    ‖𝒵.ketOfSum kets A B c‖ = ‖(bordisms.homKernel partitionFunction A B).embed c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← CStarCategory.norm_self_comp_dagger, T.inner_ketOfSum, norm_smul,
    CStarCategory.norm_id T.nonzero, mul_one, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

end TensorProductData

end Wormholes.TracePairingData.BordismDaggerFunctor
