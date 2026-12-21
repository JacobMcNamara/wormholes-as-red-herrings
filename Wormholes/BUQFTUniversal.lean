module

public import Wormholes.BUCanonicalMonoidalFunctor
public import Wormholes.BUQFTCompletion

/-!
# Universal property of the baby universe category (Proposition C.2)

Apply Lemma C.3 using the operator norm estimate just proved.
The extension inherits the symmetric monoidal structure by normality
and generation by spatial manifolds. Any two extensions are related
by a unique unitary monoidal natural isomorphism compatible with the
given identifications on bordisms, the meaning of uniqueness in (C.3).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace Wormholes.TracePairingData.BordismDaggerFunctor

open scoped CBU CBUvN

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {partitionFunction :
    PartitionFunction reflection}
  {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {𝒵 : BordismDaggerFunctor bordisms C} {targetStructure : WStar.Presentation C}

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

/-- Proposition C.2. The target hypotheses include normality of the
tensor product and W*-Cauchy completeness. The hypothesis `n`
is non-degeneracy (C.2). Faithfulness is a conclusion. -/
theorem UnitarySymmetricMonoidal.universal (L : 𝒵.UnitarySymmetricMonoidal boundaryOps partitionFunction)
    (symmetricLaws : boundaryOps.SymmetricLaws) (K : boundaryOps.FaithfulCarrier) (unitorLaws :
      boundaryOps.UnitorLaws) (traceFolds : bordisms.TraceFolds)
    (t : targetStructure.TensorNormal) (n : 𝒵.Nondegenerate targetStructure cylinders)
      (c : WStar.IsCauchyComplete.{w} C) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      CBU.monoidal symmetricLaws K unitorLaws
    letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      CBU.symmetric symmetricLaws K unitorLaws
    ∃ E : SymmetricMonoidalExtension (CBU.canonicalMonoidal.{w} (traceFolds := traceFolds) symmetricLaws K
      unitorLaws) L targetStructure,
      E.functor.Faithful ∧
      ∀ N : SymmetricMonoidalExtension (CBU.canonicalMonoidal.{w} (traceFolds :=
        traceFolds) symmetricLaws K unitorLaws) L targetStructure,
        ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
          ∀ A, (E.restriction A).hom ≫ e.hom.app (CBU.embedding.{w}.obj ⟨A⟩) =
            (N.restriction A).hom :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := CBU.monoidal symmetricLaws K
    unitorLaws
  letI : SymmetricCategory (CBU.{w} bordisms partitionFunction traceFolds) := CBU.symmetric symmetricLaws K
    unitorLaws
  letI : MonoidalPreadditive (CBU.{w} bordisms partitionFunction traceFolds) :=
    CBU.monoidalPreadditive symmetricLaws K unitorLaws
  letI : MonoidalLinear ℂ (CBU.{w} bordisms partitionFunction traceFolds) :=
    CBU.monoidalLinear symmetricLaws K unitorLaws
  universal_symmetric_extension (CBU.canonicalMonoidal symmetricLaws K unitorLaws) L (CBU.tensorAction
    symmetricLaws K unitorLaws)
    t n symmetricLaws.glue c

end Wormholes.TracePairingData.BordismDaggerFunctor
