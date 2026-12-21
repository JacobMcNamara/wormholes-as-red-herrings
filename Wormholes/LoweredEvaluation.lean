module

public import Wormholes.LoweredProduct
public import Wormholes.RectangularTrace
public import Wormholes.InsertedBasisVectors
public import Wormholes.PowerInsertion

/-!
# Summing the negative insertions over a coordinate basis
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
local notation "vn" => symmetricLaws.powerNegative sectors i j vj (𝟙 _)
local notation "mixedPower" => symmetricLaws.mixedPower sectors i
local notation "ev₀" => MorphismDiagrams.eval (symmetricLaws.mixedPowerDiagrams sectors unitorLaws twistLaws
  i tri hi hc hp hh) cylinders (symmetricLaws.integralSectorDimensions sectors)

variable (T : ∀ p, sectors.Resolution (symmetricLaws.mixedPower sectors i p))
local notation "ε" => symmetricLaws.sign twistLaws sectors i
local notation "d₀" => sectors.d cylinders i

attribute [local irreducible] MorphismDiagrams.eval mixedPowerDiagrams

private theorem lower_sign (e : ℂ) (he : e^2 = 1) (a b : ℕ) :
    e^((b+1)*(a+1)) * e = e^a * e^b * e^(b*a) := by
  rw [← pow_succ, show (b+1)*(a+1)+1 = a+b+b*a+2 by ring, pow_add, he, mul_one,
    pow_add, pow_add]

theorem powerNegative_eval (a b n m : ℕ)
    (f : symmetricLaws.prod (sectors.rep i) J ⟶ mixedPower (a,n)) (g : symmetricLaws.prod (sectors.rep i) J ⟶ mixedPower (b,m))
    (x : PowerBasisIndex d₀ n) (r : PowerBasisIndex d₀ a) (y : PowerBasisIndex d₀ m) (q : PowerBasisIndex d₀ b) :
    (∑ k : Fin d₀, ev₀ T (a+1,n) (b+1,m)
      (imageDagger partitionFunction traceFolds (vn b m g) ≫ vn a n f) (x,Fin.cons k r) (y,Fin.cons k q)) =
    ε ^ a * ε ^ b * ev₀ T (a,n) (b,m) (imageDagger partitionFunction traceFolds g ≫ f) (x,r) (y,q) := by
  let T₀ := symmetricLaws.powerResolution sectors i
  simp only [symmetricLaws.mixedPowerDiagrams_entry sectors unitorLaws twistLaws i tri hi hc hp hh T₀,
    wordAppend_succ,
    ← Finset.mul_sum]
  erw [symmetricLaws.powerFamily_trace_entry sectors twistLaws i T₀ (n+b)
    (m+a), symmetricLaws.positiveOfMixed_lowerBoth sectors unitorLaws i tri hi hc hp hh j twistLaws,
    map_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    lower_sign ε (symmetricLaws.sign_sq twistLaws sectors i), mul_assoc]

private theorem matrix_pair_sum {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
    (p : A → ℂ) (q : B → ℂ) (M : K → Matrix A B ℂ) :
    (∑ k, star p ⬝ᵥ (M k).mulVec q) = star p ⬝ᵥ (∑ k, M k).mulVec q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem powerNegative_pair (a b n m : ℕ)
    (f : symmetricLaws.prod (sectors.rep i) J ⟶ mixedPower (a,n)) (g : symmetricLaws.prod (sectors.rep i) J ⟶ mixedPower (b,m))
    (p : MixedPowerBasisIndex d₀ (a,n) → ℂ) (q : MixedPowerBasisIndex d₀ (b,m) → ℂ) :
    (∑ k : Fin d₀, star (mixedInsertDualVector ε d₀ a n (Pi.single k 1) p) ⬝ᵥ
      (ev₀ T (a+1,n) (b+1,m) (imageDagger partitionFunction traceFolds (vn b m g) ≫ vn a n f)).mulVec
        (mixedInsertDualVector ε d₀ b m (Pi.single k 1) q)) =
      star p ⬝ᵥ (ev₀ T (a,n) (b,m) (imageDagger partitionFunction traceFolds g ≫ f)).mulVec q := by
  have h : (∑ k : Fin d₀, (ev₀ T (a+1,n) (b+1,m)
      (imageDagger partitionFunction traceFolds (vn b m g) ≫ vn a n f)).submatrix
        (fun x : MixedPowerBasisIndex d₀ (a,n) => (x.1,Fin.cons k x.2))
        (fun y : MixedPowerBasisIndex d₀ (b,m) => (y.1,Fin.cons k y.2))) =
        (ε ^ a * ε ^ b) • ev₀ T (a,n) (b,m) (imageDagger partitionFunction traceFolds g ≫ f) := by
    ext ⟨x,r⟩ ⟨y,s⟩
    rw [Matrix.sum_apply]
    exact symmetricLaws.powerNegative_eval sectors unitorLaws twistLaws i tri hi hc hp hh j T a b n m f g x r y s
  simp only [mixedInsertDualVector_pair ε (symmetricLaws.sign_sq twistLaws sectors i), ← Finset.mul_sum]
  rw [matrix_pair_sum, h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
    ← pow_two, mul_pow, pow_right_comm ε a 2, pow_right_comm ε b 2, symmetricLaws.sign_sq twistLaws sectors i,
    one_pow, one_pow, one_mul, one_mul]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
