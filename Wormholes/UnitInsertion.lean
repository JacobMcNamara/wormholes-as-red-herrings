module

public import Wormholes.TensorInsertion
public import Wormholes.RepresentativeUnitors

/-!
# The tensor unit as a letter

The chosen representative of the unit acts through the canonical unit
isomorphism on every reference object. The action leaves labels and
matrix coordinates unchanged; its probes carry an arbitrary scalar
and its conjugate.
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

/-- Insert the chosen unit representative before an arbitrary represented
reference object. -/
def unitReference (unitorLaws : boundaryOps.UnitorLaws) {J : ProjectorImage bordisms partitionFunction
    traceFolds} (j : J.HSProjector) :
    J ≅ symmetricLaws.prod (sectors.rep (sectors.unitIndex spatial)) J :=
  symmetricLaws.unitLIso j unitorLaws ≪≫ symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso
    partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing
    (sectors.unitIso spatial).symm (Iso.refl J)

theorem unitReference_hom (unitorLaws : boundaryOps.UnitorLaws) {J : ProjectorImage bordisms partitionFunction
    traceFolds} (j : J.HSProjector) :
    (symmetricLaws.unitReference sectors unitorLaws j).hom = symmetricLaws.leftInsert sectors unitorLaws j := rfl

/-- The canonical reference isomorphism is unitary. -/
theorem unitReference_unitary (unitorLaws : boundaryOps.UnitorLaws)
    {J : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) :
    (symmetricLaws.unitReference sectors unitorLaws j).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.unitReference sectors unitorLaws j).hom := by
  have hu : (sectors.unitIso spatial).symm.inv = imageDagger partitionFunction traceFolds (sectors.unitIso
    spatial).symm.hom := by
    change (sectors.unitIso spatial).hom = imageDagger partitionFunction traceFolds (sectors.unitIso spatial).inv
    rw [sectors.unitIso_inv, imageDagger_invol]
  have hj : (Iso.refl J).inv = imageDagger partitionFunction traceFolds (Iso.refl J).hom :=
    (imageDagger_id partitionFunction traceFolds J).symm
  simp only [unitReference, Iso.trans_inv, Iso.trans_hom, imageDagger_comp]
  rw [symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing _ _ hu hj,
    symmetricLaws.unitLIso_unitary]

/-- Unit insertion commutes with every supported arrow between references. -/
theorem unitReference_natural (unitorLaws : boundaryOps.UnitorLaws)
    {J J' : ProjectorImage bordisms partitionFunction traceFolds}
    (j : J.HSProjector) (j' : J'.HSProjector) (f : J ⟶ J') :
    f ≫ (symmetricLaws.unitReference sectors unitorLaws j').hom =
      (symmetricLaws.unitReference sectors unitorLaws j).hom ≫
      symmetricLaws.tensorMap (𝟙 (sectors.rep (sectors.unitIndex spatial))) f :=
  symmetricLaws.leftInsert_natural sectors unitorLaws j j' f

@[simp] theorem unitReference_rep (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) :
    symmetricLaws.unitReference sectors unitorLaws ((sectors.rep i).hsProjector cylinders (sectors.minimal
      i)) = symmetricLaws.unitLSector sectors unitorLaws i := rfl

attribute [local irreducible] MorphismDiagrams.eval MorphismDiagrams.matrixSpace

/-- The tensor unit supplies a letter action on every diagram system,
without changing any of its labels. -/
def unitInsertion (unitorLaws : boundaryOps.UnitorLaws) {ι : Type*}
    {Y : ι → ProjectorImage bordisms partitionFunction traceFolds} {B : ι → Type*} [∀ i, Fintype (B i)]
    {y : ∀ i, (Y i).HSProjector} (diagrams : MorphismDiagrams Y B y) (z : ℂ) :
    MorphismDiagrams.TensorInsertion symmetricLaws sectors (sectors.rep (sectors.unitIndex spatial))
      diagrams where
  withFactor := id
  withDual := id
  insertHom j _ r _ f := imageDagger partitionFunction traceFolds ((symmetricLaws.unitReference sectors
    unitorLaws j).hom ≫ r) ≫ f
  insertDualHom j _ r _ g := ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫ r) ≫ g
  insertVector _ p := z • p
  insertDualVector _ q := (star z) • q
  move _ _ := LinearMap.id
  mem _ _ _ h := h
  matrixElement := by
    intro a b M p q
    change star (z • p) ⬝ᵥ M.mulVec q = star p ⬝ᵥ M.mulVec ((star z) • q)
    rw [star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul]
  natural := by
    intro J O J' O' j o j' o' r r' c d hr a f
    have hh : imageDagger partitionFunction traceFolds c ≫ ((symmetricLaws.unitReference sectors unitorLaws
      j').hom ≫ r') =
        ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫ r) ≫ imageDagger partitionFunction traceFolds
          d := by
      rw [← Category.assoc, symmetricLaws.unitReference_natural sectors unitorLaws j j', Category.assoc, hr,
        Category.assoc]
    have hd := congrArg (imageDagger partitionFunction traceFolds) hh
    simp only [imageDagger_comp, imageDagger_invol, Category.assoc] at hd
    simpa only [imageDagger_comp, Category.assoc] using
      congrArg (fun t => t ≫ f) hd
  eval_insertDual := by
    intro T J O j o r a b f g
    change diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T a b
        (imageDagger partitionFunction traceFolds g ≫ imageDagger partitionFunction traceFolds
          ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫ r) ≫ f) =
      diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T a b
        (imageDagger partitionFunction traceFolds (((symmetricLaws.unitReference sectors unitorLaws j).hom ≫
          r) ≫ g) ≫ f)
    apply congrArg (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T a b)
    simp only [imageDagger_comp, Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
