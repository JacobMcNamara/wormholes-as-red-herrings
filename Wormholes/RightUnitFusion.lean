module

public import Wormholes.FusionPair
public import Wormholes.OrthonormalInsertions
public import Wormholes.UnitCancellation
public import Wormholes.AssociativityUnits

/-!
# Fusion against the canonical right unit

The middle triangle transports the unit letter to the reference factor.
After moving the input letters across the pairing, the remaining composite
is the Schur coefficient of the right insertion tensored with an identity.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

open MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

attribute [local irreducible] MorphismDiagrams.eval

private theorem rightReference_comp (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (i : sectors.Index) {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)
    (f : sectors.rep i ⟶ symmetricLaws.prod (sectors.rep i) (sectors.rep (sectors.unitIndex spatial))) :
    symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.unitReference sectors unitorLaws o).hom ≫
      imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap f (𝟙 O) ≫
        (symmetricLaws.assocIso (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors
          (sectors.unitIndex spatial)) o).hom) =
      sectors.scalar cylinders ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫
        imageDagger partitionFunction traceFolds f) •
        𝟙 (symmetricLaws.prod (sectors.rep i) O) := by
  unfold tensorMap
  rw [symmetricLaws.unitReference_hom, ← symmetricLaws.middleInsert_tensor sectors unitorLaws tri.middle
    (repHSProjector cylinders sectors i) o,
    imageDagger_comp, ← symmetricLaws.assocIso_unitary, Category.assoc, Iso.hom_inv_id_assoc,
    symmetricLaws.ketBoundaryIsos.partialComposition.dagger_tensorHom,
      imageDagger_id, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp,
    Category.id_comp]
  change symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing
    ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫ imageDagger partitionFunction traceFolds f) (𝟙 O) = _
  conv_lhs => rw [sectors.scalar_same cylinders ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫
    imageDagger partitionFunction traceFolds f)]
  rw [symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_smul_left,
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_id]

private theorem referencePair_scalar {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
    {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
    (diagrams : MorphismDiagrams Y B y) (T : ∀ b, sectors.Resolution (Y b))
    {J O : ProjectorImage bordisms partitionFunction traceFolds} (f g : J ⟶ O) (c : ℂ)
    (h : g ≫ imageDagger partitionFunction traceFolds f = c • 𝟙 J) (p q : diagrams.KernelIndex J) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) f).forward p)
      ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) g).forward q) =
    c * diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p q := by
  change star p.vector ⬝ᵥ (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T p.label
    q.label
    (imageDagger partitionFunction traceFolds (imageDagger partitionFunction traceFolds g ≫ q.morphism) ≫
      imageDagger partitionFunction traceFolds f ≫ p.morphism)).mulVec q.vector = _
  rw [imageDagger_comp, imageDagger_invol, Category.assoc, ← Category.assoc g,
    h, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  simp only [map_smul, Matrix.smul_mulVec, dotProduct_smul]
  rfl

/-- Fusion with the right unit acts by the scalar of the chosen inclusion
on matching columns and vanishes on distinct columns. -/
theorem fusionPair_unit_right (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
    {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
    (diagrams : MorphismDiagrams Y B y) (i : sectors.Index)
    (C : FiberIndex cylinders sectors i → TensorInsertion symmetricLaws sectors (sectors.rep i) diagrams)
    (hC : OrthonormalInsertions C (repHSProjector cylinders sectors i))
    {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)
    (f : sectors.rep i ⟶ symmetricLaws.prod (sectors.rep i) (sectors.rep (sectors.unitIndex spatial)))
    (z a : FiberIndex cylinders sectors i) (T : ∀ b, sectors.Resolution (Y b)) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      (((C a).fusionPair (symmetricLaws.unitInsertion sectors unitorLaws diagrams 1) (C z)
        (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors (sectors.unitIndex spatial))
          o f).forward p) q =
      (if z = a then sectors.scalar cylinders ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫
        imageDagger partitionFunction traceFolds f)
       else 0) * diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p q := by
  let k := repHSProjector cylinders sectors i
  let j := repHSProjector cylinders sectors (sectors.unitIndex spatial)
  let jo := symmetricLaws.prodHSProjector j o
  let ijo := symmetricLaws.prodHSProjector k jo
  let r := symmetricLaws.tensorMap f (𝟙 O) ≫ (symmetricLaws.assocIso k j o).hom
  have hunit : ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair o jo (𝟙 _)).forward q =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.unitReference sectors unitorLaws o).hom).forward q := by
    rw [symmetricLaws.unitInsertion_forward, Category.comp_id]
    rfl
  rw [TensorInsertion.fusionPair_adjoint]
  change diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
    (((C z).adjointPair o ijo r).backward
      (((C a).adjointPair jo ijo (𝟙 _)).forward
        (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair o jo (𝟙 _)).forward q))) = _
  rw [← ((C z).adjointPair o ijo r).adjoint, (C z).adjointPair_forward_factor k o ijo r p,
    hunit, (C a).adjointPair_forward_reference k o jo (symmetricLaws.unitReference sectors unitorLaws o).hom q,
    symmetricLaws.referencePair_scalar sectors diagrams T r _ _ (symmetricLaws.rightReference_comp sectors
      unitorLaws tri i o f),
    hC.columns T o z a]
  split_ifs <;> simp only [mul_zero, zero_mul]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
