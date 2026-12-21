module

public import Wormholes.TripleOp
public import Wormholes.InsertionOperatorIdentities

/-!
# The two associations of a triple tensor product

Insert ∑ₐ Iₐ Iₐ† = 1 between two fusion stages. Right-associated
paths use reference naturality. Left-associated paths additionally use
the stated commutation of the completed fusion with the last removal.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams.OrthonormalInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  {I J K M N O : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  {α : Type*} [Fintype α] {E : α → TensorInsertion symmetricLaws sectors M diagrams} {m : M.HSProjector}
  (h : OrthonormalInsertions E m)
  (A : TensorInsertion symmetricLaws sectors I diagrams) (B' : TensorInsertion symmetricLaws sectors J diagrams)
  (C : TensorInsertion symmetricLaws sectors K diagrams) (D' : TensorInsertion symmetricLaws sectors N diagrams)
  (i : I.HSProjector) (j : J.HSProjector) (k : K.HSProjector) (l : N.HSProjector)
  (o : O.HSProjector) (T : ∀ a, sectors.Resolution (Y a))

local notation "dIntegral" => symmetricLaws.integralSectorDimensions sectors
local notation "𝓥" => diagrams.kernelSpan cylinders dIntegral T
local notation "ρ" => diagrams.refOp cylinders dIntegral T

include h

/-- Insert the decomposition of the identity for the right-associated product. -/
theorem tripleOp_right (f : M ⟶ symmetricLaws.prod J K) (g : N ⟶ symmetricLaws.prod I M) (x : 𝓥 O) :
    A.tripleOp B' C D' i j k l o T (g ≫ symmetricLaws.tensorMap (𝟙 I) f) x =
      ∑ d, B'.fusionOp C (E d) j k m o T f
        (A.fusionOp (E d) D' i m l o T g x) := by
  rw [A.tripleOp_apply, symmetricLaws.tripleRoute_right i j k m o f g, refOp_comp,
    LinearMap.comp_apply,
    A.insertionAdjoint_natural i (symmetricLaws.prodHSProjector m o)
      (symmetricLaws.prodHSProjector j (symmetricLaws.prodHSProjector k o)) T (symmetricLaws.fusionRoute j
        k o f)]
  have hs := congrArg
    (fun z => C.insertionAdjoint k o T (B'.insertionAdjoint j (symmetricLaws.prodHSProjector k o) T
      (ρ (symmetricLaws.fusionRoute j k o f) z)))
    (h.put_take o T (A.insertionAdjoint i (symmetricLaws.prodHSProjector m o) T
      (ρ (symmetricLaws.fusionRoute i m o g) (D'.insertionOp l o T x))))
  simpa only [map_sum, TensorInsertion.fusionOp_apply] using hs.symm

/-- Insert the decomposition of the identity for the left-associated product
when its fusion operators commute with the last removal. -/
theorem tripleOp_left (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction)
    (traceFolds := traceFolds))
    (f : M ⟶ symmetricLaws.prod I J) (g : N ⟶ symmetricLaws.prod M K)
    (ht : ∀ d (v : 𝓥 (symmetricLaws.prod K O)),
      A.fusionOp B' (E d) i j m o T f (C.insertionAdjoint k o T v) =
        C.insertionAdjoint k o T (A.fusionOp B' (E d) i j m (symmetricLaws.prodHSProjector k o) T f v))
    (x : 𝓥 O) :
    A.tripleOp B' C D' i j k l o T
        (g ≫ symmetricLaws.tensorMap f (𝟙 K) ≫ (symmetricLaws.assocIso i j k).hom) x =
      ∑ d, A.fusionOp B' (E d) i j m o T f
        ((E d).fusionOp C D' m k l o T g x) := by
  rw [A.tripleOp_apply, symmetricLaws.tripleRoute_left i j k m o hp f g, refOp_comp,
    LinearMap.comp_apply]
  let z := ρ (symmetricLaws.fusionRoute m k o g) (D'.insertionOp l o T x)
  calc
    _ = ∑ d, C.insertionAdjoint k o T
        (A.fusionOp B' (E d) i j m (symmetricLaws.prodHSProjector k o) T f
          ((E d).insertionAdjoint m (symmetricLaws.prodHSProjector k o) T z)) := by
      have hs := congrArg
        (fun v => C.insertionAdjoint k o T (B'.insertionAdjoint j (symmetricLaws.prodHSProjector k o) T
          (A.insertionAdjoint i (symmetricLaws.prodHSProjector j (symmetricLaws.prodHSProjector k o)) T
            (ρ (symmetricLaws.fusionRoute i j (symmetricLaws.prodHSProjector k o) f) v))))
        (h.put_take (symmetricLaws.prodHSProjector k o) T z)
      simpa only [map_sum, TensorInsertion.fusionOp_apply] using hs.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      exact (ht d ((E d).insertionAdjoint m (symmetricLaws.prodHSProjector k o) T z)).symm

end Wormholes.TracePairingData.MorphismDiagrams.OrthonormalInsertions
