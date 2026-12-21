module

public import Wormholes.BUHalfERBridges
public import Wormholes.BUTensorUnitMultiplicity
public import Wormholes.DualLabel

/-!
# The Hilbert–Schmidt description of ℋ_B^{μ̄}

The transpose of P represents μ̄. Choose a unitary isomorphism
from the chosen representative of μ̄ to the image of this transpose.
The morphisms from μ̄ to B satisfy the corresponding right support
equation. Their normalization uses ‖P‖_HS because transposition is
isometric.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

open BoundaryOps.SymmetricLaws

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

section ProjectorHomEquiv

variable (cylinders : bordisms.CylinderSemigroup) {i : sectors.Index}
  {X : ProjectorImage bordisms partitionFunction traceFolds}
  (x : X.HSProjector) (e : sectors.rep i ≅ X) {B : Obj}

/-- A state with the prescribed right support gives a supported arrow. -/
def morphismOfRightSupport (z : projSpace (regularR partitionFunction traceFolds x.ket B)) :
    X ⟶ identityProjector partitionFunction traceFolds B := by
  refine ⟨regularL partitionFunction traceFolds z.val, regularL_inBicommutant partitionFunction traceFolds _,
    fun _ _ => rfl, ?_⟩
  intro A v
  rw [← x.eq]
  change compose partitionFunction traceFolds _ _ _ z.val (compose partitionFunction traceFolds _ _ _ x.ket
    v) = _
  have hz : compose partitionFunction traceFolds _ _ _ z.val x.ket = z.val := projSpace_fixed _ z
  rw [← compose_assoc, hz]
  rfl

/-- First change the representative of the simple source, then take its
outgoing ket in the unscaled geometric norm. -/
def projectorHomEquiv (B : Obj) :
    (sectors.rep i ⟶ identityProjector partitionFunction traceFolds B) ≃ₗ[ℂ] ↥(projSpace
      (regularR partitionFunction traceFolds x.ket B)) where
  toFun f := ⟨x.outKet (e.inv ≫ f), (mem_projSpace _ _).mpr
    (x.outKet_compose_ket cylinders (e.inv ≫ f))⟩
  invFun z := e.hom ≫ morphismOfRightSupport x z
  left_inv f := by
    have hf : morphismOfRightSupport x (B := B) ⟨x.outKet (e.inv ≫ f),
        (mem_projSpace _ _).mpr (x.outKet_compose_ket cylinders (e.inv ≫ f))⟩ = e.inv ≫ f :=
      Subtype.ext (x.outKet_regular (e.inv ≫ f))
    exact (congrArg (e.hom ≫ ·) hf).trans (e.hom_inv_id_assoc _)
  right_inv z := by
    apply Subtype.ext
    change x.outKet (e.inv ≫ e.hom ≫ morphismOfRightSupport x z) = z.val
    rw [e.inv_hom_id_assoc]
    exact projSpace_fixed _ z
  map_add' f g := by
    apply Subtype.ext
    exact (congrArg x.outKet (Preadditive.comp_add _ _ _ e.inv f g)).trans (x.outKet_add _ _)
  map_smul' c f := by
    apply Subtype.ext
    exact (congrArg x.outKet (Linear.comp_smul _ _ _ e.inv c f)).trans (x.outKet_smul _ _)

theorem projectorHomEquiv_norm (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (f : sectors.rep i ⟶ identityProjector partitionFunction traceFolds B) :
    ‖projectorHomEquiv sectors cylinders x e B f‖ = ‖f‖ * ‖x.ket‖ := by
  have hd : imageDagger partitionFunction traceFolds e.inv = e.hom := by rw [he, imageDagger_invol]
  have hs : (e.inv ≫ f) ≫ imageDagger partitionFunction traceFolds (e.inv ≫ f) =
      ((‖f‖ ^ 2 : ℝ) : ℂ) • 𝟙 X := by
    rw [imageDagger_comp, hd, Category.assoc, ← Category.assoc f,
      sectors.scalar_same cylinders (f ≫ imageDagger partitionFunction traceFolds f), scalar_dagger_comp_self,
      Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]
  have hg := x.outKet_inner_postcomp (e.inv ≫ f) (𝟙 _) (e.inv ≫ f)
  rw [Category.id_comp, hs, x.outKet_smul, x.outKet_id cylinders, inner_smul_right,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← mul_pow] at hg
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (Complex.ofReal_injective hg)

/-- Divide by the Hilbert–Schmidt norm of the projector to obtain an
isometry for any unitarily isomorphic representative. -/
def normalizedProjectorEquiv (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (hx : ‖x.ket‖ ≠ 0) (B : Obj) :
    (sectors.rep i ⟶ identityProjector partitionFunction traceFolds B) ≃ₗᵢ[ℂ] ↥(projSpace
      (regularR partitionFunction traceFolds x.ket B)) where
  toFun f := (‖x.ket‖ : ℂ)⁻¹ • projectorHomEquiv sectors cylinders x e B f
  invFun z := (projectorHomEquiv sectors cylinders x e B).symm ((‖x.ket‖ : ℂ) • z)
  left_inv f := by
    dsimp only
    rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hx), LinearEquiv.symm_apply_apply]
  right_inv z := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hx)]
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm, RingHom.id_apply]
  norm_map' f := by
    change ‖(‖x.ket‖ : ℂ)⁻¹ • projectorHomEquiv sectors cylinders x e B f‖ = ‖f‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), projectorHomEquiv_norm sectors cylinders x e he, mul_comm ‖f‖,
      inv_mul_cancel_left₀ hx]

/-- Identify the Hom space from μ in 𝒞_BU with the Hilbert space of
morphisms satisfying the right support equation. -/
def homFromSectorEquiv (he : e.inv = imageDagger partitionFunction traceFolds e.hom)
    (hx : ‖x.ket‖ ≠ 0) (B : Obj) :
    HomFromSector.{w} sectors cylinders i B ≃ₗᵢ[ℂ] ↥(projSpace (regularR partitionFunction traceFolds x.ket
      B)) :=
  projectedMultiplicityEquiv.{w} partitionFunction traceFolds (sectors.rep i)
    (identityProjector partitionFunction traceFolds B)
    (sector_simple.{w} sectors cylinders i) (normalizedProjectorEquiv sectors cylinders x e he hx B)

end ProjectorHomEquiv

/-- The right support of the transpose lives on the conjugate boundary. -/
abbrev HSFromDualSector (i : sectors.Index) (B : Obj) :=
  ↥(projSpace (regularR partitionFunction traceFolds (symmetricLaws.ketBoundaryIsos.transposeEnd
    partitionFunction (sectors.rep i).obj (repHSProjector cylinders sectors i).ket) B))

variable (i : sectors.Index) {B : Obj}

theorem hsFromDualSector_fixed (z : HSFromDualSector symmetricLaws sectors i B) :
    compose partitionFunction traceFolds _ _ _ z.val (symmetricLaws.ketBoundaryIsos.transposeEnd
      partitionFunction (sectors.rep i).obj (repHSProjector cylinders sectors i).ket) =
      z.val :=
  projSpace_fixed _ z

/-- The unitary identifying ℋ_B^{μ̄} with the space defined by the transpose of P. -/
def dualSectorEquiv (B : Obj) :
    HomFromSector.{w} sectors cylinders (symmetricLaws.dualSectorIndex sectors i) B ≃ₗᵢ[ℂ] HSFromDualSector
      symmetricLaws sectors i B :=
  homFromSectorEquiv.{w} sectors cylinders (symmetricLaws.dualHSProjector (repHSProjector cylinders sectors i))
    (symmetricLaws.dualSectorIso sectors i)
    (symmetricLaws.dualSectorIso_unitary sectors i) (by rw [symmetricLaws.dual_norm]; exact sectors.ket_norm_ne_zero cylinders i) B

theorem dualSectorEquiv_val (f : HomFromSector.{w} sectors cylinders (symmetricLaws.dualSectorIndex sectors
    i) B) :
    (dualSectorEquiv.{w} symmetricLaws sectors i B f).val =
      (‖(repHSProjector cylinders sectors i).ket‖ : ℂ)⁻¹ • (symmetricLaws.dualHSProjector (repHSProjector
        cylinders sectors i)).outKet
        ((symmetricLaws.dualSectorIso sectors i).inv ≫ compressFromSector sectors cylinders f) := by
  rw [← symmetricLaws.dual_norm (repHSProjector cylinders sectors i)]
  rfl

end Wormholes.TracePairingData.CBU
