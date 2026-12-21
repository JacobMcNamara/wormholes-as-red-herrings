module

public import Wormholes.MatrixAction
public import Wormholes.PowerCharacter

/-!
# A group action on a projected boundary with a prescribed character

The character is tested in the regular Hilbert space of a projection
before choosing a resolution. Passing to the amplified coordinates of
any resolution gives a pair of matrix actions with equal characters.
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


namespace ProjectorImage

variable {J E : Type*} [Group J] [Fintype E]
  {X : ProjectorImage bordisms partitionFunction traceFolds}

structure TracedAction (X : ProjectorImage bordisms partitionFunction traceFolds) (M : MatrixAction J E) where
  hsProjector : X.HSProjector
  act : J → (X ⟶ X)
  one : act 1 = 𝟙 X
  mul : ∀ g h, act (g * h) = act h ≫ act g
  dagger : ∀ g, imageDagger partitionFunction traceFolds (act g) = act g⁻¹
  trace : ∀ g, (M.mat g).trace =
    inner ℂ hsProjector.ket ((act g).val X.obj hsProjector.ket)

namespace TracedAction

variable {M : MatrixAction J E} (a : X.TracedAction M)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds} (cylinders :
    bordisms.CylinderSemigroup) (decomposition : sectors.Resolution X)

def matrix (g : J) := decomposition.decomposition.operator cylinders decomposition.decomposition (a.act g)

theorem character (hi : sectors.IntegralSectorDimensions cylinders) :
    CommonCharacter M.mat (a.matrix cylinders decomposition) where
  one_left := M.one
  mul_left := M.mul
  star_left := M.dagger
  one_right := by
    unfold matrix
    rw [a.one, SectorRepresentatives.SectorDecomposition.operator_id]
    congr!
  mul_right g h := by
    unfold matrix
    rw [a.mul, SectorRepresentatives.SectorDecomposition.operator_comp _ cylinders decomposition.decomposition]
  star_right g := by
    unfold matrix
    rw [← SectorRepresentatives.SectorDecomposition.operator_dagger, a.dagger]
  trace g := (a.trace g).trans (decomposition.trace_operator cylinders hi (a.act g) _ a.hsProjector.eq)

/-- No fixed basis for any projection other than the chosen resolution is used. -/
def resolution (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) : sectors.Resolution X :=
  Classical.choice (sectors.exists_resolution _ _ a.hsProjector.eq)

end TracedAction
end ProjectorImage

namespace BoundaryOps.SymmetricLaws

variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (twistLaws : boundaryOps.TwistLaws)
      (i : sectors.Index) (n : ℕ)

def wordAction : MatrixAction (Equiv.Perm (Fin n)) (Fin n → Fin (sectors.d cylinders i)) where
  mat := gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) n
  one := (symmetricLaws.powerCharacter sectors twistLaws i n).one_left
  mul := gradedWord_mul _ _ _
  dagger := gradedWord_adjoint _ _ _

def tracedPower : (symmetricLaws.powerObj sectors i n).TracedAction (symmetricLaws.wordAction sectors twistLaws
    i n) where
  hsProjector := symmetricLaws.powerHSProjector sectors i n
  act σ := (symmetricLaws.powerAction sectors i n σ).hom
  one := symmetricLaws.powerAction_id sectors i n
  mul := symmetricLaws.powerAction_mul sectors i n
  dagger := symmetricLaws.powerAction_adjoint sectors i n
  trace σ := ((symmetricLaws.powerCharacter sectors twistLaws i n).trace σ).trans
    ((symmetricLaws.powerResolution sectors i n).trace_operator cylinders
      (symmetricLaws.integralSectorDimensions sectors)
      (symmetricLaws.powerAction sectors i n σ).hom _ (symmetricLaws.powerHSProjector sectors i n).eq).symm

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
