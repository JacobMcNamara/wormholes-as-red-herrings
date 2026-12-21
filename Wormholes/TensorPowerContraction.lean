module

public import Wormholes.DualizeFirstOutput
public import Wormholes.PowerEval
public import Wormholes.DualizedActionEquivariance

/-!
# The contraction to a power of arbitrary degree

After one positive factor has been moved, the product of two contractions
is still a supported arrow on the entire remaining power. The two group
actions before and after contraction are intertwined by the tail embedding.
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

abbrev singleDual :=
  symmetricLaws.prod (symmetricLaws.powerObj sectors i (n+1)) (symmetricLaws.dualObj ((sectors.rep
    i).hsProjector cylinders (sectors.minimal i)))

def singleAction : (symmetricLaws.singleDual sectors i n).TracedAction
    ((symmetricLaws.wordAction sectors twistLaws i (n+1)).leftTensor (Fin (sectors.d cylinders i))) :=
  symmetricLaws.leftTraced (symmetricLaws.tracedPower sectors twistLaws i (n+1))
    (symmetricLaws.dualHSProjector ((sectors.rep i).hsProjector cylinders (sectors.minimal i)))
      (Fin (sectors.d cylinders i)) (by
      rw [symmetricLaws.dualHSProjector_inner, sectors.repHSProjector_inner cylinders
        (symmetricLaws.integralSectorDimensions sectors) i, Fintype.card_fin])

def dualizePowerOutput : (symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i (n+1)) →ₗ[ℂ]
    (symmetricLaws.singleDual sectors i n ⟶ symmetricLaws.powerObj sectors i n) where
  toFun := fun f => symmetricLaws.dualizeFirstOutput (symmetricLaws.powerHSProjector sectors i n)
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    (symmetricLaws.powerHSProjector sectors i (n+1)) f
  map_add' f g := by
    unfold dualizeFirstOutput
    erw [Preadditive.add_comp, map_add]
  map_smul' c f := by
    rw [RingHom.id_apply]
    unfold dualizeFirstOutput
    erw [Linear.smul_comp]
    exact (symmetricLaws.dualizeRightOutputEquiv (symmetricLaws.powerHSProjector sectors i (n+1))
      (symmetricLaws.powerHSProjector sectors i n)
      ((sectors.rep i).hsProjector cylinders (sectors.minimal i))).map_smul c _

theorem dualizePowerOutput_post (f : symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i
    (n+1))
    (g : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.powerObj sectors i n) :
    symmetricLaws.dualizePowerOutput sectors i n f ≫ g = symmetricLaws.dualizePowerOutput sectors i n (f ≫
      symmetricLaws.powerPad sectors i n g) :=
  symmetricLaws.dualizeFirstOutput_post (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i n)
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) (symmetricLaws.powerHSProjector sectors i
      (n+1)) f g

theorem dualizePowerOutput_pre (f g : symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.powerObj sectors i
    (n+1)) :
    symmetricLaws.tensorMap f (𝟙 (symmetricLaws.dualObj ((sectors.rep i).hsProjector cylinders
      (sectors.minimal i)))) ≫ symmetricLaws.dualizePowerOutput sectors i n g =
      symmetricLaws.dualizePowerOutput sectors i n (f ≫ g) :=
  symmetricLaws.dualizeFirstOutput_pre (symmetricLaws.powerHSProjector sectors i n)
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
    (symmetricLaws.powerHSProjector sectors i (n+1)) (symmetricLaws.powerHSProjector sectors i (n+1)) f g

theorem dualizePowerOutput_partial (f g : symmetricLaws.powerObj sectors i (n+1) ⟶
    symmetricLaws.powerObj sectors i (n+1)) :
    imageDagger partitionFunction traceFolds (symmetricLaws.dualizePowerOutput sectors i n f) ≫
      symmetricLaws.dualizePowerOutput sectors i n g =
      symmetricLaws.powerPartial sectors i n (imageDagger partitionFunction traceFolds f ≫ g) :=
  symmetricLaws.dualizeFirstOutput_partial (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i n)
    ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) (symmetricLaws.powerHSProjector sectors i
      (n+1)) f g

theorem dualizePowerOutput_pairing (f g : symmetricLaws.powerObj sectors i (n+1) ⟶
    symmetricLaws.powerObj sectors i (n+1)) :
    inner ℂ ((symmetricLaws.singleAction sectors twistLaws i n).hsProjector.outKet
      (symmetricLaws.dualizePowerOutput sectors i n f))
      ((symmetricLaws.singleAction sectors twistLaws i n).hsProjector.outKet (symmetricLaws.dualizePowerOutput
        sectors i n g)) =
      inner ℂ ((symmetricLaws.powerHSProjector sectors i (n+1)).outKet f)
        ((symmetricLaws.powerHSProjector sectors i (n+1)).outKet g) := by
  let v := (sectors.rep i).hsProjector cylinders (sectors.minimal i)
  let x := symmetricLaws.powerHSProjector sectors i (n+1)
  let y := symmetricLaws.powerHSProjector sectors i n
  exact (symmetricLaws.dualizeRightOutputEquiv_inner x y v (f ≫ (symmetricLaws.swapIso v y).hom)
    (g ≫ (symmetricLaws.swapIso v y).hom)).trans
      (x.outKet_inner_post (symmetricLaws.swapIso v y) (symmetricLaws.swapIso_unitary v y) f g)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
