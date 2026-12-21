module

public import Wormholes.InsertionMorphism
public import Wormholes.UnitCancellation
public import Wormholes.HeadHexagon

/-!
# Exchange with the unit letter

The triangle and hexagon identify exchange with the unit representative
with canonical unit insertion. Thus the unit letter exchanges with every
letter on individual states, before taking the state kernel.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)

/-- Head exchange is natural in its first factor. -/
theorem headSwap_first_natural {V V' K J : ProjectorImage bordisms partitionFunction traceFolds}
    (v : V.HSProjector) (v' : V'.HSProjector) (k : K.HSProjector) (j : J.HSProjector) (f : V ⟶ V') :
    symmetricLaws.tensorMap f (𝟙 (symmetricLaws.prod K J)) ≫ (symmetricLaws.headSwap v' k j).hom =
      (symmetricLaws.headSwap v k j).hom ≫ symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.tensorMap f (𝟙 J)) := by
  have hleft : symmetricLaws.tensorMap f (𝟙 (symmetricLaws.prod K J)) ≫ (symmetricLaws.assocIso v' k j).inv =
      (symmetricLaws.assocIso v k j).inv ≫ symmetricLaws.tensorMap (symmetricLaws.tensorMap f (𝟙 K)) (𝟙 J) := by
    apply (cancel_mono (symmetricLaws.assocIso v' k j).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have he := symmetricLaws.assocIso_natural v k j v' k j f (𝟙 K) (𝟙 J)
    simp only [TensorData.PartialComposition.tensorHom_id] at he
    rw [he, Iso.inv_hom_id_assoc]
  have hmiddle :
      symmetricLaws.tensorMap (symmetricLaws.tensorMap f (𝟙 K)) (𝟙 J) ≫
          symmetricLaws.tensorMap (symmetricLaws.swapIso v' k).hom (𝟙 J) =
        symmetricLaws.tensorMap (symmetricLaws.swapIso v k).hom (𝟙 J) ≫
          symmetricLaws.tensorMap (symmetricLaws.tensorMap (𝟙 K) f) (𝟙 J) := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]
    exact congrArg (fun a => symmetricLaws.tensorMap a (𝟙 J)) (symmetricLaws.swapIso_natural v k v' k f (𝟙 K))
  have hright :
      symmetricLaws.tensorMap (symmetricLaws.tensorMap (𝟙 K) f) (𝟙 J) ≫ (symmetricLaws.assocIso k v' j).hom =
        (symmetricLaws.assocIso k v j).hom ≫ symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.tensorMap f (𝟙 J)) :=
    symmetricLaws.assocIso_natural k v j k v' j (𝟙 K) f (𝟙 J)
  rw [symmetricLaws.headSwap_hom, symmetricLaws.headSwap_hom]
  rw [← Category.assoc (symmetricLaws.tensorMap f (𝟙 (symmetricLaws.prod K J)))
    (symmetricLaws.assocIso v' k j).inv,
    hleft]
  simp only [Category.assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (symmetricLaws.tensorMap f (𝟙 K)) (𝟙 J))
    (symmetricLaws.tensorMap (symmetricLaws.swapIso v' k).hom (𝟙 J)), hmiddle]
  simp only [Category.assoc]
  rw [hright]

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (unitorLaws :
  boundaryOps.UnitorLaws)
  {K J : ProjectorImage bordisms partitionFunction traceFolds} (k : K.HSProjector) (j : J.HSProjector)

/-- Exchange past the chosen unit representative is determined by the unit references. -/
theorem headSwap_unitReference (tri : boundaryOps.Triangles)
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    (symmetricLaws.headSwap (repHSProjector cylinders sectors (sectors.unitIndex spatial)) k j).hom =
      (symmetricLaws.unitReference sectors unitorLaws (symmetricLaws.prodHSProjector k j)).inv ≫
        symmetricLaws.tensorMap (𝟙 K) (symmetricLaws.unitReference sectors unitorLaws j).hom := by
  apply (cancel_epi (symmetricLaws.unitReference sectors unitorLaws (symmetricLaws.prodHSProjector k j)).hom).mp
  rw [Iso.hom_inv_id_assoc]
  change ((symmetricLaws.unitLIso (symmetricLaws.prodHSProjector k j) unitorLaws).hom ≫
      symmetricLaws.tensorMap (sectors.unitIso spatial).inv (𝟙 (symmetricLaws.prod K J))) ≫
        (symmetricLaws.headSwap (repHSProjector cylinders sectors (sectors.unitIndex spatial)) k j).hom =
      symmetricLaws.tensorMap (𝟙 K) ((symmetricLaws.unitLIso j unitorLaws).hom ≫ symmetricLaws.tensorMap
        (sectors.unitIso spatial).inv (𝟙 J))
  rw [Category.assoc, symmetricLaws.headSwap_first_natural (ProjectorImage.emptyHSProjector partitionFunction
    traceFolds spatial)
    (repHSProjector cylinders sectors (sectors.unitIndex spatial)) k j (sectors.unitIso spatial).inv,
    symmetricLaws.headSwap_empty_of_hexagon k j unitorLaws tri hh]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

variable {ι : Type*} {Y : ι → ProjectorImage bordisms partitionFunction traceFolds} {B : ι → Type*}
  [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector} (diagrams : MorphismDiagrams Y B y)

open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.eval MorphismDiagrams.matrixSpace

/-- Universal unit insertion is precisely canonical reference change. -/
theorem unitInsertion_insertFactor_reference (p : diagrams.KernelIndex J) :
    (symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).insertFactor (repHSProjector cylinders sectors
      (sectors.unitIndex spatial)) j p =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.unitReference sectors unitorLaws j).hom).forward p := by
  rw [TensorInsertion.insertFactor, symmetricLaws.unitInsertion_forward]
  simp only [Category.comp_id]
  rfl

/-- The two unit-exchange orders agree on individual states. -/
theorem unitInsertion_exchange_state (A : TensorInsertion symmetricLaws sectors K diagrams)
    (tri : boundaryOps.Triangles) (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)) (p : diagrams.KernelIndex J) :
    (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.headSwap (repHSProjector cylinders sectors (sectors.unitIndex spatial)) k j).hom).forward
      ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).insertFactor (repHSProjector cylinders
        sectors (sectors.unitIndex spatial)) (symmetricLaws.prodHSProjector k j)
        (A.insertFactor k j p)) =
      A.insertFactor k (symmetricLaws.prodHSProjector (repHSProjector cylinders sectors (sectors.unitIndex
        spatial)) j)
        ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).insertFactor (repHSProjector cylinders
          sectors (sectors.unitIndex spatial)) j p) := by
  rw [symmetricLaws.unitInsertion_insertFactor_reference, symmetricLaws.unitInsertion_insertFactor_reference,
    ← diagrams.referencePair_comp_forward, symmetricLaws.headSwap_unitReference sectors unitorLaws k j tri hh,
    Iso.hom_inv_id_assoc]
  exact (A.adjointPair_forward_reference k j
    (symmetricLaws.prodHSProjector (repHSProjector cylinders sectors (sectors.unitIndex spatial)) j)
      (symmetricLaws.unitReference sectors unitorLaws j).hom p).symm

/-- The unit letter exchanges with every letter with scalar one. -/
theorem unitInsertion_exchanges (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
    (tri : boundaryOps.Triangles) (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)) :
    TensorInsertion.Exchanges (symmetricLaws.unitInsertion sectors unitorLaws diagrams 1)
      (repHSProjector cylinders sectors (sectors.unitIndex spatial)) A k 1 := by
  intro T J j p q
  rw [symmetricLaws.unitInsertion_exchange_state sectors unitorLaws k j diagrams A tri hh p, one_mul]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
