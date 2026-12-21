module

public import Wormholes.BUExchangeSquare
public import Wormholes.BUMixedTwist
public import Wormholes.BUOverlapConjugation

/-!
# Transport of the tensor action by exchange

Exchange moves the twist through the conjugate leg by mixed twist
naturality. The ordinary swap interchanges the two actions. The resulting
second leg has both boundaries relabeled by the given double identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {A B C V X Y W X' Y' : Obj}

/-- Relabel the incoming boundary in the direction of a given identification. -/
def preUnitary (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (e : boundaryOps.Iso X Y) (V : Obj) :
    bordisms.HSHom partitionFunction X V ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction Y V :=
  ((bordisms.dagger partitionFunction).trans (ketBoundaryIsos.postUnitary partitionFunction V e)).trans
    (bordisms.dagger partitionFunction)

theorem preUnitary_ket (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (e : boundaryOps.Iso X Y)
    (f : bordisms.Hom X V) :
    preUnitary ketBoundaryIsos partitionFunction e V (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (boundaryOps.pre e f) := by
  simp only [preUnitary, LinearIsometryEquiv.trans_apply, bordisms.dagger_ket, ketBoundaryIsos.postUnitary_ket,
    pre]

theorem preUnitary_seam (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (e : boundaryOps.Iso X Y) (g : bordisms.HSHom partitionFunction X V)
      (x : bordisms.HSHom partitionFunction W X) :
    compose partitionFunction traceFolds _ _ _ (preUnitary ketBoundaryIsos partitionFunction e V g)
      (ketBoundaryIsos.postUnitary partitionFunction W e x) =
      compose partitionFunction traceFolds _ _ _ g x := by
  simp only [preUnitary, LinearIsometryEquiv.trans_apply,
    ketBoundaryIsos.postUnitary_dagger_compose partitionFunction traceFolds gluing, bordisms.dagger_invol]

variable (symmetricLaws : boundaryOps.SymmetricLaws) (partitionFunction : PartitionFunction reflection)
  (traceFolds : bordisms.TraceFolds)

/-- Change both boundary labels by the prescribed double identifications. -/
def doubleConjugationHS (B V : Obj) :
    bordisms.HSHom partitionFunction B V ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction (kets.bar (kets.bar B))
      (kets.bar (kets.bar V)) :=
  (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.double B) V).trans
    (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar (kets.bar B)) (boundaryOps.double V))

theorem doubleConjugationHS_ket (f : bordisms.Hom B V) :
    doubleConjugationHS symmetricLaws partitionFunction B V (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.double V)
        (boundaryOps.pre (boundaryOps.double B) f)) := by
  rw [doubleConjugationHS, LinearIsometryEquiv.trans_apply, preUnitary_ket,
    symmetricLaws.ketBoundaryIsos.postUnitary_ket]

theorem preUnitary_pair (e : boundaryOps.Iso X X') (d : boundaryOps.Iso Y Y')
    (f : bordisms.HSHom partitionFunction X A) (g : bordisms.HSHom partitionFunction Y B) :
    preUnitary symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.pair e d) _ (disjointUnion.tensor
      partitionFunction _ _ _ _ f g) =
      disjointUnion.tensor partitionFunction _ _ _ _ (preUnitary symmetricLaws.ketBoundaryIsos
        partitionFunction e A f) (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction d B g) := by
  simp only [preUnitary, LinearIsometryEquiv.trans_apply, disjointUnion.tensor_dagger,
    symmetricLaws.ketBoundaryIsos.postUnitary_tensor partitionFunction e d (symmetricLaws.posts.pair e d)]

/-- Transport two arrows and their common input through arbitrary
identifications of all four component boundaries. -/
theorem postPair_intertwines (e : boundaryOps.Iso X X') (d : boundaryOps.Iso Y Y')
    (a : boundaryOps.Iso A C) (b : boundaryOps.Iso B V)
    (f : bordisms.HSHom partitionFunction X A) (g : bordisms.HSHom partitionFunction Y B)
      (x : bordisms.HSHom partitionFunction W (disjointUnion.obj X Y)) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction W (boundaryOps.pair a b)
      (compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ f g) x) =
      compose partitionFunction traceFolds _ _ _
        (disjointUnion.tensor partitionFunction _ _ _ _
          (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction X' a
            (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction e A f))
          (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction Y' b
            (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction d B g)))
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction W (boundaryOps.pair e d) x) := by
  rw [← preUnitary_seam symmetricLaws.ketBoundaryIsos symmetricLaws.glue partitionFunction traceFolds
    (boundaryOps.pair e d), preUnitary_pair,
    symmetricLaws.ketBoundaryIsos.postUnitary_compose partitionFunction symmetricLaws.glue traceFolds,
      symmetricLaws.ketBoundaryIsos.postUnitary_tensor partitionFunction a b (symmetricLaws.posts.pair a b)]

theorem post_pre_ident (f : bordisms.HSHom partitionFunction A B) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.ident B)
      (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.ident A) B f) = f := by
  simp only [preUnitary, LinearIsometryEquiv.trans_apply, symmetricLaws.ketBoundaryIsos.postUnitary_id
    partitionFunction _ symmetricLaws.posts.ident,
    bordisms.dagger_invol]

include traceFolds in
theorem post_pre_twist (f : bordisms.HSHom partitionFunction A B) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.twist B)
      (preUnitary symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.twist A) B f) = f := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd f g hf hg => simp only [map_add, hf, hg]
  | hsmul c f hf => simp only [map_smul, hf]
  | hket f =>
    rw [preUnitary_ket, ← mixedTwist_ket symmetricLaws partitionFunction traceFolds,
      symmetricLaws.ketBoundaryIsos.postUnitary_ket, symmetricLaws.swaps.invol]

/-- Exchange transports the first action to the doubly relabeled
second factor and the second action to the first factor. -/
theorem exchangePair_intertwines (f : bordisms.HSHom partitionFunction (kets.bar A) (kets.bar C))
    (g : bordisms.HSHom partitionFunction B V)
    (x : bordisms.HSHom partitionFunction spatial.empty (disjointUnion.obj B (kets.bar A))) :
    symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (exchangePair boundaryOps C V)
        (compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ g f) x) =
      compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ f
        (doubleConjugationHS symmetricLaws partitionFunction B V g))
        (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (exchangePair boundaryOps
          A B) x) := by
  simp only [exchangePair, twistedSwap, symmetricLaws.ketBoundaryIsos.postUnitary_mul partitionFunction _ _ _
    (symmetricLaws.posts.comp _ _)]
  rw [postPair_intertwines symmetricLaws partitionFunction traceFolds (boundaryOps.ident B)
    (boundaryOps.twist (kets.bar A)), post_pre_ident,
    post_pre_twist symmetricLaws partitionFunction traceFolds, KetBoundaryIsos.swap_compose partitionFunction
      traceFolds symmetricLaws.coherent,
    postPair_intertwines symmetricLaws partitionFunction traceFolds (boundaryOps.ident (kets.bar A))
      (boundaryOps.double B), post_pre_ident]
  rfl

end Wormholes.TracePairingData.CBU
