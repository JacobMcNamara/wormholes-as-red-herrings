module

public import Wormholes.PowerPadding

/-!
# Consistency of character transfer as the tensor degree changes

Adding an identical sector enlarges the permutation group. Even for
the enlarged action, restriction to padded operators is the padding
of the original transfer. The reverse partial trace also commutes with
transfer. Neither assertion requires the tested operator to be generated
by permutations.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

abbrev powerEval :=
  symmetricLaws.actionTransfer sectors (symmetricLaws.tracedPower sectors twistLaws i n)
    (symmetricLaws.powerResolution sectors i n)

theorem powerEval_partial (g : symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i (n+1)) :
    symmetricLaws.powerEval sectors twistLaws i n (symmetricLaws.powerPartial sectors i n g) =
      wordPartial (sectors.d cylinders i) n (symmetricLaws.powerEval sectors twistLaws i (n+1) g) := by
  refine symmetricLaws.actionTransfer_intertwine sectors (symmetricLaws.tracedPower sectors twistLaws i (n+1))
    (symmetricLaws.tracedPower sectors twistLaws i n)
    (symmetricLaws.powerResolution sectors i (n+1)) (symmetricLaws.powerResolution sectors i n)
    (wordPartial (sectors.d cylinders i) n) (symmetricLaws.powerPartial sectors i n)
      (symmetricLaws.powerPartial_pair sectors twistLaws i n) ?_ g
  intro k
  exact ⟨_,symmetricLaws.powerPad_pair sectors twistLaws i n k,
    fun f => symmetricLaws.powerPartial_pairing sectors i n (symmetricLaws.powerAction sectors i n k).hom f⟩

theorem powerEval_pad (g : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) :
    symmetricLaws.powerEval sectors twistLaws i (n+1) (symmetricLaws.powerPad sectors i n g) =
      wordPad (sectors.d cylinders i) n (symmetricLaws.powerEval sectors twistLaws i n g) := by
  refine symmetricLaws.actionTransfer_intertwine sectors (symmetricLaws.tracedPower sectors twistLaws i n)
    (symmetricLaws.tracedPower sectors twistLaws i (n+1))
    (symmetricLaws.powerResolution sectors i n) (symmetricLaws.powerResolution sectors i (n+1))
    (wordPad (sectors.d cylinders i) n) (symmetricLaws.powerPad sectors i n)
      (symmetricLaws.powerPad_pair sectors twistLaws i n) ?_ g
  intro k
  refine ⟨_,symmetricLaws.powerPartial_pair sectors twistLaws i n k,?_⟩
  intro f
  have he := symmetricLaws.powerPartial_pairing sectors i n f (symmetricLaws.powerAction sectors i (n+1) k).hom
  have hs := congrArg (starRingEnd ℂ) he.symm
  simp only [inner_conj_symm] at hs
  exact hs

theorem powerEval_pad_entry (g : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n)
    (a b : Fin (sectors.d cylinders i)) (x y : Fin n → Fin (sectors.d cylinders i)) :
    symmetricLaws.powerEval sectors twistLaws i (n+1) (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) g)
      (Fin.cons a x) (Fin.cons b y) =
      if a = b then symmetricLaws.powerEval sectors twistLaws i n g x y else 0 := by
  change symmetricLaws.powerEval sectors twistLaws i (n+1) (symmetricLaws.powerPad sectors i n g) _ _ = _
  rw [symmetricLaws.powerEval_pad, wordPad_cons]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
