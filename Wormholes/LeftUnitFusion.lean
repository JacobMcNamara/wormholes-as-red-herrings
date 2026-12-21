module

public import Wormholes.FusionPair
public import Wormholes.OrthonormalInsertions
public import Wormholes.UnitCancellation
public import Wormholes.AssociativityUnits

/-!
# Fusion with the canonical left unit letter
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.eval

/-- Every arrow from a simple representative into its left-unit product
is the unitor times the conjugate Schur coefficient. -/
theorem unitL_arrow_scalar (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
    (f : sectors.rep i ⟶ symmetricLaws.prod (sectors.rep (sectors.unitIndex spatial)) (sectors.rep i)) :
    f = star (sectors.scalar cylinders ((symmetricLaws.unitLSector sectors unitorLaws i).hom ≫
      imageDagger partitionFunction traceFolds f)) •
      symmetricLaws.leftInsert sectors unitorLaws (repHSProjector cylinders sectors i) := by
  have hd := congrArg (imageDagger partitionFunction traceFolds)
    (sectors.scalar_same cylinders ((symmetricLaws.unitLSector sectors unitorLaws i).hom ≫
      imageDagger partitionFunction traceFolds f))
  simp only [imageDagger_comp, imageDagger_invol, imageDagger_smul,
    imageDagger_id, ← symmetricLaws.unitLSector_unitary] at hd
  have hh := congrArg (fun g => g ≫ (symmetricLaws.unitLSector sectors unitorLaws i).hom) hd
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
    Category.id_comp, repHSProjector, symmetricLaws.leftInsert_rep] using hh

/-- The left unit cancels from fusion, leaving a frame column coefficient. -/
theorem fusionPair_unit_left (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
    {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
    (diagrams : MorphismDiagrams Y B y) (i : sectors.Index)
    (C : FiberIndex cylinders sectors i → TensorInsertion symmetricLaws sectors (sectors.rep i) diagrams)
    (hC : OrthonormalInsertions C (repHSProjector cylinders sectors i))
    {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)
    (f : sectors.rep i ⟶ symmetricLaws.prod (sectors.rep (sectors.unitIndex spatial)) (sectors.rep i)) (t : ℂ)
    (hf : f = star t • symmetricLaws.leftInsert sectors unitorLaws (repHSProjector cylinders sectors i))
    (z a : FiberIndex cylinders sectors i) (T : ∀ b, sectors.Resolution (Y b)) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).fusionPair (C a) (C z)
        (repHSProjector cylinders sectors (sectors.unitIndex spatial))
          (repHSProjector cylinders sectors i) o f).forward p) q =
      (if z = a then t else 0) * diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions
        sectors) T p q := by
  let k := repHSProjector cylinders sectors i
  let jo := symmetricLaws.prodHSProjector k o
  let ijo := symmetricLaws.prodHSProjector (repHSProjector cylinders sectors (sectors.unitIndex spatial)) jo
  let r := symmetricLaws.tensorMap f (𝟙 O) ≫
    (symmetricLaws.assocIso (repHSProjector cylinders sectors (sectors.unitIndex spatial)) k o).hom
  have hr : r = star t • (symmetricLaws.unitReference sectors unitorLaws jo).hom := by
    dsimp only [r]
    rw [hf]
    change symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (star t • symmetricLaws.leftInsert sectors unitorLaws k) (𝟙 O) ≫ _ = _
    rw [symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_smul_left, Linear.smul_comp,
      symmetricLaws.leftInsert_tensor sectors unitorLaws tri.left]
    rfl
  change diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
    (((C a).adjointPair o jo (𝟙 _)).backward
      (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair jo ijo (𝟙 _)).backward
        (((C z).adjointPair o ijo r).forward p))) q = _
  erw [((C a).adjointPair o jo (𝟙 _)).symm o jo |>.adjoint]
  rw [(C z).adjointPair_forward_factor k o ijo r p, symmetricLaws.unitInsertion_backward]
  change star (((C z).adjointPair o jo (𝟙 _)).forward p).vector ⬝ᵥ
    (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T
      (((C z).adjointPair o jo (𝟙 _)).forward p).label
      (((C a).adjointPair o jo (𝟙 _)).forward q).label
      (imageDagger partitionFunction traceFolds (((C a).adjointPair o jo (𝟙 _)).forward q).morphism ≫
        (((symmetricLaws.unitReference sectors unitorLaws jo).hom ≫ 𝟙 _) ≫
          (imageDagger partitionFunction traceFolds r ≫
            (((C z).adjointPair o jo (𝟙 _)).forward p).morphism)))).mulVec
      (((C a).adjointPair o jo (𝟙 _)).forward q).vector = _
  rw [hr, imageDagger_smul, star_star, ← symmetricLaws.unitReference_unitary]
  simp only [Category.comp_id, Linear.smul_comp, Linear.comp_smul,
    Iso.hom_inv_id_assoc, map_smul, Matrix.smul_mulVec, dotProduct_smul]
  change t * diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
    (((C z).adjointPair o jo (𝟙 _)).forward p)
    (((C a).adjointPair o jo (𝟙 _)).forward q) = _
  rw [hC.columns T o z a]
  split_ifs <;> simp only [mul_zero, zero_mul]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
