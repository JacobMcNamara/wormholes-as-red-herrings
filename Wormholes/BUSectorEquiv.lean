module

public import Wormholes.BUSectorFunctor
public import Wormholes.SectorGenerators
public import Wormholes.SectorGeneratorInnerProduct
public import Wormholes.VonNeumannSectorAction

/-!
# The two descriptions of ℋ_A^μ

Write μ as the image of a minimal projector P. The categorical Hom
space from μ to A has the norm determined by f†f = ‖f‖² 1_μ.
The corresponding Hilbert–Schmidt morphisms satisfy zP = z and carry
the norm from the inner product (7.6). To make the identification
unitary, divide the ket of f by the norm of the ket of P.
-/

@[expose] public noncomputable section

open CategoryTheory InnerProductSpace

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup) {i : sectors.Index} {A B : Obj}

theorem scalar_dagger_comp_self {X : ProjectorImage bordisms partitionFunction traceFolds} (f : sectors.rep i ⟶
    X) :
    sectors.scalar cylinders (f ≫ imageDagger partitionFunction traceFolds f) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  apply sectors.scalar_eq
  apply (imageHomEquiv.{0} (sectors.rep i) (sectors.rep i)).injective
  rw [map_smul]
  let g := imageEmbedding.{0}.map f
  have hg := sectorGram_spec (sector_simple.{0} sectors cylinders i) g g
  rw [sectorGram_self, show ‖g‖ = ‖f‖ from imageEmbedding_norm.{0} f] at hg
  change imageEmbedding.{0}.map (f ≫ imageDagger partitionFunction traceFolds f) = _
  rw [Functor.map_comp, imageEmbedding_dagger]
  exact hg

/-- The ket of a morphism μ → A in the Hilbert–Schmidt space zP = z. -/
def boundaryKet (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A) :
    sectors.HSFromSector cylinders i A := sectors.sectorKet cylinders f

theorem boundaryKet_add (f g : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A) :
    boundaryKet sectors cylinders (f + g) = boundaryKet sectors cylinders f + boundaryKet sectors cylinders g :=
  sectors.sectorKet_add cylinders f g

theorem boundaryKet_smul (c : ℂ) (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A) :
    boundaryKet sectors cylinders (c • f) = c • boundaryKet sectors cylinders f :=
  sectors.sectorKet_smul cylinders c f

theorem ket_arrow (x : sectors.HSFromSector cylinders i A) : boundaryKet sectors cylinders
    (sectors.sectorMorphism cylinders x) = x :=
  sectors.sectorKet_sectorMorphism cylinders x

theorem boundaryKet_norm (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A) :
    ‖boundaryKet sectors cylinders f‖ = ‖f‖ * ‖(repHSProjector cylinders sectors i).ket‖ := by
  have hg := sectors.sectorKet_gram cylinders f f
  rw [scalar_dagger_comp_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_pow, ← mul_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at hg
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (Complex.ofReal_injective hg)

/-- The unitary identification obtained by dividing by ‖P‖_HS. -/
def normalizedSectorMap (i : sectors.Index) (A : Obj) :
    (sectors.rep i ⟶ identityProjector partitionFunction traceFolds A) ≃ₗᵢ[ℂ] sectors.HSFromSector cylinders
      i A where
  toFun f := (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • boundaryKet sectors cylinders f
  invFun x := sectors.sectorMorphism cylinders ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ) • x)
  left_inv f := by
    change sectors.sectorMorphism cylinders ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ) •
      ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • boundaryKet sectors cylinders f)) = f
    rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i))]
    exact sectors.sectorMorphism_sectorKet cylinders f
  right_inv x := by
    change (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • boundaryKet sectors cylinders
      (sectors.sectorMorphism cylinders ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ) • x)) = x
    rw [ket_arrow,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (sectors.ket_norm_ne_zero cylinders i))]
  map_add' f g := by rw [boundaryKet_add, smul_add]
  map_smul' c f := by rw [boundaryKet_smul, smul_comm, RingHom.id_apply]
  norm_map' f := by
    change ‖(‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • boundaryKet sectors cylinders f‖ = ‖f‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), boundaryKet_norm, mul_comm ‖f‖,
      inv_mul_cancel_left₀ (sectors.ket_norm_ne_zero cylinders i)]

/-- The same identification for the Hom space in 𝒞_BU. -/
def sectorEquiv (i : sectors.Index) (A : Obj) :
    (ofProjector.{w} (sectors.rep i) ⟶ ofProjector.{w} (identityProjector partitionFunction traceFolds A))
      ≃ₗᵢ[ℂ] sectors.HSFromSector cylinders i A :=
  (imageHomEquiv.{w} (sectors.rep i) (identityProjector partitionFunction traceFolds A)).symm.trans
    (normalizedSectorMap sectors cylinders i A)

theorem normalizedSectorMap_natural (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds A)
    (u : identityProjector partitionFunction traceFolds A ⟶ identityProjector partitionFunction traceFolds B) :
    normalizedSectorMap sectors cylinders i B (f ≫ u) =
      sectors.hsSectorMap cylinders i u.val u.property.1 (normalizedSectorMap sectors cylinders i A f) := by
  change (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • boundaryKet sectors cylinders (f ≫ u) =
    sectors.hsSectorMap cylinders i u.val u.property.1
      ((‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • boundaryKet sectors cylinders f)
  exact ((sectors.hsSectorMap cylinders i (A := A) (B := B) u.val u.property.1).map_smul
    (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ (boundaryKet sectors cylinders f)).symm

end Wormholes.TracePairingData.CBU
