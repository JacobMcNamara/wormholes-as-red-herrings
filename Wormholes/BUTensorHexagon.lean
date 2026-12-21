module

public import Wormholes.BUReindexTensor
public import Wormholes.GeometricCoherence
public import Wormholes.BUTensorSumIso

/-!
# The two braiding hexagons for Hilbert sums

On each path, the summand bijections give the same permutation. It remains
to compare the composite boundary maps. Faithfulness reduces each such
equality to the action on the three parts of a disjoint union.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier)

local infixr:70 " ⊠ " => tensor disjointUnion
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

/-- Compare the summand bijections and the boundary maps separately. -/
theorem reindex_eq_of_pointwise {X Y : BUSum.{w} bordisms partitionFunction traceFolds}
    {e e' : Y.Index ≃ X.Index}
    {v : ∀ j, boundaryOps.Iso (X.summand (e j)) (Y.summand j)}
    {v' : ∀ j, boundaryOps.Iso (X.summand (e' j)) (Y.summand j)}
    (he : ∀ j, e j = e' j) (hv : ∀ j, HEq (v j) (v' j)) :
    reindex symmetricLaws e v = reindex symmetricLaws e' v' := by
  have h : e = e' := Equiv.ext he
  subst e'
  have h' : v = v' := funext (fun j => eq_of_heq (hv j))
  rw [h']

theorem reindex_comp_three {X Y V W : BUSum.{w} bordisms partitionFunction traceFolds}
    (e : Y.Index ≃ X.Index) (v : ∀ j, boundaryOps.Iso (X.summand (e j)) (Y.summand j))
    (e' : V.Index ≃ Y.Index) (v' : ∀ j, boundaryOps.Iso (Y.summand (e' j)) (V.summand j))
    (e'' : W.Index ≃ V.Index) (v'' : ∀ j, boundaryOps.Iso (V.summand (e'' j)) (W.summand j)) :
    reindex symmetricLaws e v ≫ reindex symmetricLaws e' v' ≫ reindex symmetricLaws e'' v'' =
      reindex (X := X) (Y := W) symmetricLaws ((e''.trans e').trans e)
        (fun j => boundaryOps.comp (boundaryOps.comp (v'' j) (v' (e'' j))) (v (e' (e'' j)))) := by
  rw [reindex_comp symmetricLaws e' v' e'' v'', reindex_comp]
  rfl

include C in
theorem boundaryHexagon_forward (A B E : Obj) :
    boundaryOps.comp (boundaryOps.comp (boundaryOps.assoc B E A) (boundaryOps.swap A (disjointUnion.obj B E)))
      (boundaryOps.assoc A B E) =
      boundaryOps.comp (boundaryOps.comp (boundaryOps.pair (boundaryOps.ident B) (boundaryOps.swap A E))
        (boundaryOps.assoc B A E))
        (boundaryOps.pair (boundaryOps.swap A B) (boundaryOps.ident E)) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor (disjointUnion.obj A B) E).symm.surjective x
  · obtain ⟨x | x, rfl⟩ := (C.tensor A B).symm.surjective x <;> simp [C.comp, C.ident]
  · simp [C.comp, C.ident]

include C in
theorem boundaryHexagon_reverse (A B E : Obj) :
    boundaryOps.comp (boundaryOps.comp (boundaryOps.reassoc E A B) (boundaryOps.swap (disjointUnion.obj A
      B) E)) (boundaryOps.reassoc A B E) =
      boundaryOps.comp (boundaryOps.comp (boundaryOps.pair (boundaryOps.swap A E) (boundaryOps.ident B))
        (boundaryOps.reassoc A E B))
        (boundaryOps.pair (boundaryOps.ident A) (boundaryOps.swap B E)) := by
  apply C.ext
  intro x
  obtain ⟨x | x, rfl⟩ := (C.tensor A (disjointUnion.obj B E)).symm.surjective x
  · simp [C.comp, C.ident]
  · obtain ⟨x | x, rfl⟩ := (C.tensor B E).symm.surjective x <;> simp [C.comp, C.ident]

variable (X Y V : BUSum.{w} bordisms partitionFunction traceFolds)

/-- Reassociate a sum by postcomposing with geometric reverse association. -/
def tensorReassoc : X ⊠ Y ⊠ V ⟶ (X ⊠ Y) ⊠ V :=
  reindex (X := X ⊠ Y ⊠ V) (Y := (X ⊠ Y) ⊠ V) symmetricLaws (Equiv.prodAssoc _ _ _)
    (fun p => boundaryOps.reassoc (X.summand p.1.1) (Y.summand p.1.2) (V.summand p.2))

include C in
theorem dagger_tensorAssoc : dagger (tensorAssoc symmetricLaws X Y V) = tensorReassoc symmetricLaws X Y V := by
  have hi : tensorAssoc symmetricLaws X Y V ≫ tensorReassoc symmetricLaws X Y V = 𝟙 _ := by
    unfold tensorAssoc tensorReassoc
    erw [reindex_comp, ← reindex_ident symmetricLaws ((X ⊠ Y) ⊠ V)]
    apply reindex_eq_of_pointwise
    · intro p; rfl
    · rintro ⟨⟨i,j⟩,k⟩
      exact heq_of_eq (C.reassoc_assoc (X.summand i) (Y.summand j) (V.summand k))
  calc
    _ = dagger (tensorAssoc symmetricLaws X Y V) ≫ tensorAssoc symmetricLaws X Y V ≫
      tensorReassoc symmetricLaws X Y V := by
      rw [hi, Category.comp_id]
    _ = _ := by erw [← Category.assoc, tensorAssoc, dagger_reindex, Category.id_comp]

include C in
theorem tensorHexagon_forward :
    tensorAssoc symmetricLaws X Y V ≫ tensorSwap symmetricLaws X (Y ⊠ V) ≫ tensorAssoc symmetricLaws Y V X =
      (tensorSwap symmetricLaws X Y ⊠ₘ 𝟙 V) ≫ tensorAssoc symmetricLaws Y X V ≫
        (𝟙 Y ⊠ₘ tensorSwap symmetricLaws X V) := by
  rw [← reindex_ident symmetricLaws V, ← reindex_ident symmetricLaws Y]
  unfold tensorAssoc tensorSwap
  erw [tensorMap_reindex symmetricLaws, tensorMap_reindex symmetricLaws, reindex_comp_three symmetricLaws,
    reindex_comp_three symmetricLaws]
  apply reindex_eq_of_pointwise
  · intro p; rfl
  · rintro ⟨j,k,i⟩
    exact heq_of_eq (boundaryHexagon_forward C (X.summand i) (Y.summand j) (V.summand k))

include C in
theorem tensorHexagon_reverse :
    dagger (tensorAssoc symmetricLaws X Y V) ≫ tensorSwap symmetricLaws (X ⊠ Y) V ≫
      dagger (tensorAssoc symmetricLaws V X Y) =
      (𝟙 X ⊠ₘ tensorSwap symmetricLaws Y V) ≫ dagger (tensorAssoc symmetricLaws X V Y) ≫
        (tensorSwap symmetricLaws X V ⊠ₘ 𝟙 Y) := by
  rw [← reindex_ident symmetricLaws X, ← reindex_ident symmetricLaws Y]
  simp only [dagger_tensorAssoc symmetricLaws C]
  unfold tensorReassoc tensorSwap
  erw [tensorMap_reindex symmetricLaws, tensorMap_reindex symmetricLaws, reindex_comp_three symmetricLaws,
    reindex_comp_three symmetricLaws]
  apply reindex_eq_of_pointwise
  · intro p; rfl
  · rintro ⟨⟨k,i⟩,j⟩
    exact heq_of_eq (boundaryHexagon_reverse C (X.summand i) (Y.summand j) (V.summand k))

end Wormholes.TracePairingData.BUSum
