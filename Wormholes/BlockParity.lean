module

public import Wormholes.BlockFront
public import Wormholes.PartialTraceHomogeneous

/-!
# From twist eigenvalues to the structural laws for blocks
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory
open scoped Classical

open Matrix


universe u


open scoped Kronecker

namespace MorphismDiagrams

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (symmetricLaws : boundaryOps.SymmetricLaws) {V : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {v : ∀ a, (V a).HSProjector} {B : κ → Type u} [∀ a, Fintype (B a)]

theorem blockLaws_of_twistEigen (s : κ → κ → ℂ)
    (he : ∀ a, symmetricLaws.TwistEigen (v a) (s a a))
    (hs : ∀ a b, s a b ^ 2 = 1) (hr : ∀ a b, s a b = s b a)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (v a) (v b))
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    BlockLaws symmetricLaws v s where
  diagonal a := {
    sq := (he a).square
    trace := (he a).partialTraceOfSymmetry
    invol := symmetricLaws.selfSwap_of_inverse _ hi
    dualityTensor := hc a a
    square := symmetricLaws.swapSquare_of_pentagon _ _ hp }
  sq := hs
  symm := hr
  inverse := fun a b {_} y => symmetricLaws.headSwap_inv (v a) (v b) y hi
  dualityTensor := hc
  square a b c := symmetricLaws.biSwapSquare_of_pentagon (v a) (v b) (v c) hp

/-- The block sign is the product of the signs from crossing every pair of letters. -/
def powerSign (e : ℂ) (a b : ℕ) := e ^ (a * b)

theorem powerSign_self (e : ℂ) (he : e ^ 2 = 1) (a : ℕ) :
    powerSign e a a = e ^ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have hn : (a+1)*(a+1) = a*a + 2*a + 1 := by ring
    unfold powerSign at *
    rw [hn, pow_succ, pow_add, pow_mul e 2, he, one_pow, mul_one, ih, pow_succ]

theorem powerBlockLaws (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (twistLaws :
    boundaryOps.TwistLaws) (i : sectors.Index)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
      (symmetricLaws.powerHSProjector sectors i b))
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    BlockLaws symmetricLaws (symmetricLaws.powerHSProjector sectors i)
      (powerSign (symmetricLaws.sign twistLaws sectors i)) := by
  refine blockLaws_of_twistEigen symmetricLaws _ ?_ ?_ ?_ hi hc hp
  · intro a
    rw [powerSign_self _ (symmetricLaws.sign_sq twistLaws sectors i)]
    exact symmetricLaws.powerTwistEigen sectors twistLaws i a
  · intro a b
    unfold powerSign
    rw [← pow_mul, mul_comm _ 2, pow_mul, symmetricLaws.sign_sq, one_pow]
  · intro a b
    simp only [powerSign, mul_comm a b]

end MorphismDiagrams
end Wormholes.TracePairingData
