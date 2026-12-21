module

public import Wormholes.BUQFTContract
public import Wormholes.BUQFTFormal

/-!
# Bounding ‖𝒵(𝒪)‖ by the Hilbert–Schmidt norm

Appendix C uses the replica moments (C.4)–(C.5). The proof here
first takes an endomorphism 𝒪 ∶ A → A and evaluates a gluing of
two kets with operators on the other boundary. The C*-identity
computes the norm of the resulting fourth power of 𝒵(𝒪†𝒪) as
‖𝒵(𝒪)‖⁸. The ket norm and the tensor product estimate give
‖𝒵(𝒪)‖ ≤ ‖𝒪‖₂. Iterated squaring will give the operator norm bound.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

section Powers

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

local notation "adj" => TauCeti.dagger

private theorem eighth {X : C} (a : X ⟶ X) :
    ‖(((a ≫ adj a) ≫ a) ≫ (adj a ≫ a)) ≫ adj ((a ≫ adj a) ≫ a)‖ = ‖a‖ ^ 8 := by
  let b := a ≫ adj a
  let c := b ≫ adj b
  calc
    _ = ‖c ≫ adj c‖ := by simp only [c, b, dagger_comp, dagger_dagger, Category.assoc]
    _ = _ := by
      rw [CStarCategory.norm_self_comp_dagger, show ‖c‖ = ‖b‖ ^ 2 from
        CStarCategory.norm_self_comp_dagger b, show ‖b‖ = ‖a‖ ^ 2 from
        CStarCategory.norm_self_comp_dagger a]
      ring

end Powers

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [MonoidalCategory C] {𝒵 : BordismDaggerFunctor bordisms C}

namespace TensorProductData

variable (T : 𝒵.TensorProductData boundaryOps partitionFunction) {A B X Y V W : Obj}

local notation "adj" => TauCeti.dagger

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

open scoped WStar.HomNorm

theorem norm_insert_le (u : 𝒵.obj spatial.empty ⟶ 𝒵.obj (disjointUnion.obj A (kets.bar A)))
    (a : 𝒵.obj A ⟶ 𝒵.obj A) :
    ‖T.insert A u a (a ≫ adj a)‖ ≤ ‖u‖ * ‖a‖ ^ 3 := by
  refine (CStarCategory.norm_comp_le _ _).trans ?_
  rw [WStar.norm_comp_unitary _ (T.iso_unitary _), CStarCategory.norm_self_comp_dagger]
  refine (mul_le_mul_of_nonneg_left (T.norm_pair_le u a) (sq_nonneg _)).trans_eq ?_
  ring

include T in
theorem endo_le_hilbert (gluing : boundaryOps.Gluing) (x : bordisms.Hom A A →₀ ℂ) :
    ‖𝒵.linearExtension A A x‖ ≤ ‖(bordisms.homKernel partitionFunction A A).embed x‖ := by
  let a := 𝒵.linearExtension A A x
  let u := 𝒵.ketOfSum kets A A x
  let v := T.insert A u a (a ≫ adj a)
  let t := T.iso (boundaryOps.exchangeOuterLeft A (kets.bar A))
  have he : ‖(v ≫ t) ≫ adj v‖ = ‖a‖ ^ 8 := by
    have h := T.contract_formal gluing x x x (bordisms.formalComp (bordisms.formalAdjoint x) x) x
      (bordisms.formalComp (bordisms.formalAdjoint x) x)
    rw [𝒵.linearExtension_comp, 𝒵.linearExtension_adjoint] at h
    exact (congrArg norm h).trans (eighth a)
  have h : ‖a‖ ^ 8 ≤ ‖u‖ ^ 2 * ‖a‖ ^ 6 := by
    rw [← he]
    refine (CStarCategory.norm_comp_le _ _).trans ?_
    rw [WStar.norm_comp_unitary _ (T.iso_unitary _), CStarCategory.norm_dagger, ← sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (T.norm_insert_le u a) 2).trans_eq ?_
    ring
  rw [← T.norm_ketOfSum]
  rcases (norm_nonneg a).eq_or_lt with ha | ha
  · exact ha.ge.trans (norm_nonneg u)
  apply (sq_le_sq₀ (norm_nonneg a) (norm_nonneg u)).mp
  exact le_of_mul_le_mul_right (by rw [← pow_add]; exact h) (pow_pos ha 6)

end TensorProductData

end Wormholes.TracePairingData.BordismDaggerFunctor
