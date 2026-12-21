module

public import Wormholes.RaisedProduct
public import Wormholes.DoubleSweep
public import Wormholes.InsertedBasisVectors
public import Wormholes.PowerInsertion

/-!
# The exact matrix entries and orthogonality of positive insertions
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MorphismDiagrams

variable {J : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector)

local notation "vj" => symmetricLaws.prodHSProjector (repHSProjector cylinders sectors i) j
local notation "vp" => symmetricLaws.powerPositive sectors i j vj (𝟙 _)
local notation "mixedPower" => symmetricLaws.mixedPower sectors i
local notation "ev₀" => MorphismDiagrams.eval (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws
  i tri hi hc hp hh) cylinders (symmetricLaws.integralSectorDimensions sectors)

variable (T : ∀ p, sectors.Resolution (symmetricLaws.mixedPower sectors i p))
local notation "ε" => symmetricLaws.sign twistLaws sectors i
local notation "d₀" => sectors.d cylinders i

attribute [local irreducible] MorphismDiagrams.eval mixedPowerDiagrams

theorem powerPositive_eval (a b n m : ℕ) (f : J ⟶ mixedPower (a,n)) (g : J ⟶ mixedPower (b,m))
    (k l : Fin d₀) (x : PowerBasisIndex d₀ n) (r : PowerBasisIndex d₀ a)
    (y : PowerBasisIndex d₀ m) (q : PowerBasisIndex d₀ b) :
    ev₀ T (a,n+1) (b,m+1) (imageDagger partitionFunction traceFolds (vp b m g) ≫ vp a n f)
      (Fin.cons k x,r) (Fin.cons l y,q) =
    if k = l then ε ^ a * ε ^ b *
      ev₀ T (a,n) (b,m) (imageDagger partitionFunction traceFolds g ≫ f) (x,r) (y,q) else 0 := by
  let T₀ := symmetricLaws.powerResolution sectors i
  rw [symmetricLaws.mixedPowerDiagrams_entry sectors unitorLaws twistLaws i tri hi hc hp hh T₀,
    symmetricLaws.mixedPowerDiagrams_entry sectors unitorLaws twistLaws i tri hi hc hp hh T₀,
    symmetricLaws.positiveOfMixed_raiseBoth sectors unitorLaws i tri hi hc hp hh j,
    symmetricLaws.doubleSweep_eval sectors unitorLaws twistLaws i (symmetricLaws.headCoherence_of_hexagon
      unitorLaws tri hp hh) hi T₀]
  split <;> ring

theorem powerPositive_pair (a b n m : ℕ) (f : J ⟶ mixedPower (a,n)) (g : J ⟶ mixedPower (b,m))
    (k l : Fin d₀) (p : MixedPowerBasisIndex d₀ (a,n) → ℂ) (q : MixedPowerBasisIndex d₀ (b,m) → ℂ) :
    star (mixedInsertVector ε d₀ a n (Pi.single k 1) p) ⬝ᵥ
      (ev₀ T (a,n+1) (b,m+1) (imageDagger partitionFunction traceFolds (vp b m g) ≫ vp a n f)).mulVec
        (mixedInsertVector ε d₀ b m (Pi.single l 1) q) =
      if k = l then star p ⬝ᵥ
        (ev₀ T (a,n) (b,m) (imageDagger partitionFunction traceFolds g ≫ f)).mulVec q else 0 := by
  have h : (ev₀ T (a,n+1) (b,m+1) (imageDagger partitionFunction traceFolds (vp b m g) ≫ vp a n f)).submatrix
      (fun x : MixedPowerBasisIndex d₀ (a,n) => (Fin.cons k x.1,x.2))
      (fun y : MixedPowerBasisIndex d₀ (b,m) => (Fin.cons l y.1,y.2)) =
        if k = l then (ε ^ a * ε ^ b) •
          ev₀ T (a,n) (b,m) (imageDagger partitionFunction traceFolds g ≫ f) else 0 := by
    ext ⟨x,r⟩ ⟨y,s⟩
    rw [Matrix.submatrix_apply, symmetricLaws.powerPositive_eval sectors unitorLaws twistLaws i tri hi hc
      hp hh j T]
    split <;> rfl
  rw [mixedInsertVector_pair ε (symmetricLaws.sign_sq twistLaws sectors i), h]
  split
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← pow_two,
      mul_pow, pow_right_comm ε a 2, pow_right_comm ε b 2, symmetricLaws.sign_sq twistLaws sectors i,
      one_pow, one_pow, one_mul, one_mul]
  · simp

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
