module

public import Wormholes.MorphismFamily
public import Wormholes.PowerSpan

/-!
# Paired permutations for every tensor power of one representative

Distinct degrees are assigned independent spaces. Their relationship
under adding and closing a common leading factor holds for all diagrams.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)

abbrev powerFamilyDiagrams := MorphismDiagrams.family cylinders (symmetricLaws.powerObj sectors i)
  (fun n => Fin n → Fin (sectors.d cylinders i)) (symmetricLaws.wordAction sectors twistLaws i)
    (symmetricLaws.tracedPower sectors twistLaws i)

theorem powerFamilyDiagrams_pad {m n : ℕ}
    (p : MatrixMorphismPair (symmetricLaws.powerObj sectors i n) (symmetricLaws.powerObj sectors i m)
      (Fin n → Fin (sectors.d cylinders i)) (Fin m → Fin (sectors.d cylinders i)))
    (hp : p ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom m n) :
    ((((1 : Matrix (Fin (sectors.d cylinders i)) (Fin (sectors.d cylinders i)) ℂ) ⊗ₖ p.1).submatrix
      (Fin.consEquiv (n := m) (fun _ => Fin (sectors.d cylinders i))).symm
      (Fin.consEquiv (n := n) (fun _ => Fin (sectors.d cylinders i))).symm),
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) p.2) ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws
        i).hom (m+1) (n+1) := by
  unfold powerFamilyDiagrams at *
  by_cases h : m = n
  · subst n
    rw [MorphismDiagrams.family_diag] at hp ⊢
    exact symmetricLaws.powerPad_span sectors twistLaws i m p hp
  · rw [MorphismDiagrams.family_offDiag _ _ _ _ _ m n h, Submodule.mem_bot] at hp
    subst p
    simp [tensorMap, TensorData.PartialComposition.tensorHom_zero_right, Prod.mk_zero_zero]
    exact Submodule.zero_mem _

theorem powerFamilyDiagrams_close {m n : ℕ}
    (p : MatrixMorphismPair (symmetricLaws.powerObj sectors i (n+1)) (symmetricLaws.powerObj sectors i (m+1))
      (Fin (n+1) → Fin (sectors.d cylinders i)) (Fin (m+1) → Fin (sectors.d cylinders i)))
    (hp : p ∈ (symmetricLaws.powerFamilyDiagrams sectors twistLaws i).hom (m+1) (n+1)) :
    ((Matrix.of fun a b => ∑ c : Fin (sectors.d cylinders i), p.1 (Fin.cons c a) (Fin.cons c b)),
      symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i m)
        ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) p.2) ∈ (symmetricLaws.powerFamilyDiagrams
          sectors twistLaws i).hom m n := by
  unfold powerFamilyDiagrams at *
  by_cases h : m = n
  · subst n
    rw [MorphismDiagrams.family_diag] at hp ⊢
    exact symmetricLaws.powerPartial_span sectors twistLaws i m p hp
  · rw [MorphismDiagrams.family_offDiag _ _ _ _ _ _ _ (mt Nat.succ.inj h), Submodule.mem_bot] at hp
    subst p
    have he : (Matrix.of fun a b => ∑ c : Fin (sectors.d cylinders i),
        (0 : Matrix (Fin (m+1) → Fin (sectors.d cylinders i)) (Fin (n+1) → Fin (sectors.d cylinders i)) ℂ)
          (Fin.cons c a) (Fin.cons c b)) = 0 := by ext; simp
    rw [Prod.fst_zero, Prod.snd_zero, he]
    erw [map_zero]
    exact Submodule.zero_mem _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
