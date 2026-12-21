module

public import Wormholes.BUCompareSum

/-!
# Reindexing a sum in a larger universe

The external labels can belong to a smaller universe than the permitted
indexing universe of the completed category. The comparison with an
orthogonal resolution uses the small labels without introducing new
summands.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds}

variable {I : Type (max v r)} (A : I → CBU.{max t v r} bordisms partitionFunction traceFolds)

abbrev liftedSum := sum (fun k : ULift.{t} I => A k.down)

def liftedSumIn (i : I) : A i ⟶ liftedSum.{t} A :=
  ιSum (fun k : ULift.{t} I => A k.down) (ULift.up i)

theorem liftedSum_ext {f g : liftedSum.{t} A ⟶ Y}
    (h : ∀ i, liftedSumIn.{t} A i ≫ f = liftedSumIn.{t} A i ≫ g) : f = g :=
  sum_hom_ext (fun k : ULift.{t} I => A k.down) (fun j => h j.down)

theorem exists_liftedSum_unitary (j : ∀ i, A i ⟶ X)
    (hi : ∀ i, j i ≫ dagger (j i) = 𝟙 _)
    (ho : ∀ i k, i ≠ k → j i ≫ dagger (j k) = 0)
    (ht : ∀ f g : X ⟶ X, (∀ i, j i ≫ f = j i ≫ g) → f = g) :
    ∃ e : liftedSum.{t} A ≅ X, e.inv = dagger e.hom ∧
      ∀ i, liftedSumIn.{t} A i ≫ e.hom = j i := by
  obtain ⟨e,he,hι⟩ := exists_sum_unitary (fun k : ULift.{t} I => A k.down)
    (fun k => j k.down) (fun k => hi k.down)
    (fun k l h => ho _ _ (fun eq => h (congrArg ULift.up eq)))
    (fun f g h => ht f g (fun i => h (ULift.up i)))
  exact ⟨e,he,fun i => hι (ULift.up i)⟩

end Wormholes.TracePairingData.CBU
