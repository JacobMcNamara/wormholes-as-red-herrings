module

public import Wormholes.BUQFTKet

/-!
# Left contraction for linear combinations in the target

Use the six-variable gluing identity before quotienting by the null
ideal. In particular this proof does not yet require the representation
to descend to the quotient.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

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

/-- Insert the name of an endomorphism with two spectator arrows in the target. -/
def insert (A : Obj) (u : 𝒵.obj spatial.empty ⟶ 𝒵.obj (disjointUnion.obj A (kets.bar A)))
    (b c : 𝒵.obj A ⟶ 𝒵.obj A) : 𝒵.obj A ⟶ 𝒵.obj (disjointUnion.obj (disjointUnion.obj A (kets.bar A)) A) :=
  (c ≫ T.iso (boundaryOps.unitL A)) ≫ T.pair u b

theorem insert_map (f b c : bordisms.Hom A A) :
    T.insert A (𝒵.map (kets.ketBordism A A f)) (𝒵.map b) (𝒵.map c) =
      𝒵.map (boundaryOps.insertLeft A f b c) := by
  rw [insert, T.pair_map, BoundaryOps.insertLeft, 𝒵.comp, T.post]

theorem contract_map (gluing : boundaryOps.Gluing) (f g b c d e : bordisms.Hom A A) :
    (T.insert A (𝒵.map (kets.ketBordism A A g)) (𝒵.map d) (𝒵.map e) ≫
      T.iso (boundaryOps.exchangeOuterLeft A (kets.bar A))) ≫
      adj (T.insert A (𝒵.map (kets.ketBordism A A f)) (𝒵.map b) (𝒵.map c)) =
    ((𝒵.map e ≫ 𝒵.map d) ≫ (adj (𝒵.map f) ≫ 𝒵.map g)) ≫ adj (𝒵.map c ≫ 𝒵.map b) := by
  rw [T.insert_map, T.insert_map, ← T.post, ← 𝒵.adjoint, ← 𝒵.comp, gluing.contractLeft]
  simp only [𝒵.comp, 𝒵.adjoint]

variable [DaggerPreadditive C] [DaggerLinear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

theorem contract_formal (gluing : boundaryOps.Gluing) (f g b c d e : bordisms.Hom A A →₀ ℂ) :
    (T.insert A (𝒵.ketOfSum kets A A g) (𝒵.linearExtension A A d) (𝒵.linearExtension A A e) ≫
      T.iso (boundaryOps.exchangeOuterLeft A (kets.bar A))) ≫
      adj (T.insert A (𝒵.ketOfSum kets A A f) (𝒵.linearExtension A A b) (𝒵.linearExtension A A c)) =
    ((𝒵.linearExtension A A e ≫ 𝒵.linearExtension A A d) ≫ (adj (𝒵.linearExtension A A f) ≫
      𝒵.linearExtension A A g)) ≫
      adj (𝒵.linearExtension A A c ≫ 𝒵.linearExtension A A b) := by
  unfold insert
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a x ha hx =>
    simp only [map_add, T.add_pair, Preadditive.comp_add, dagger_add, Preadditive.add_comp, ha, hx]
  | single f r =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add a x ha hx =>
      simp only [map_add, T.add_pair, Preadditive.comp_add, Preadditive.add_comp, ha, hx]
    | single g s =>
      induction b using Finsupp.induction_linear with
      | zero => simp
      | add a x ha hx => simp only [map_add, T.pair_add, Preadditive.comp_add, dagger_add, ha, hx]
      | single b p =>
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add a x ha hx =>
          simp only [map_add, Preadditive.add_comp, dagger_add, Preadditive.comp_add, ha, hx]
        | single c q =>
          induction d using Finsupp.induction_linear with
          | zero => simp
          | add a x ha hx =>
            simp only [map_add, T.pair_add, Preadditive.comp_add, Preadditive.add_comp, ha, hx]
          | single d u =>
            induction e using Finsupp.induction_linear with
            | zero => simp
            | add a x ha hx => simp only [map_add, Preadditive.add_comp, ha, hx]
            | single e v =>
              have h := T.contract_map gluing f g b c d e
              unfold insert at h
              simp only [linearExtension, ketOfSum, Finsupp.linearCombination_single, T.pair_smul, T.smul_pair,
                Linear.smul_comp, Linear.comp_smul, dagger_smul, h, smul_smul, star_mul]
              ring_nf

end TensorProductData

end Wormholes.TracePairingData.BordismDaggerFunctor
