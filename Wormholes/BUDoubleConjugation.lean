module

public import Wormholes.BUConjugateLimit
public import Wormholes.BUAuxiliaryConjugation
public import Wormholes.AntiunitaryTransport

/-!
# Conjugation on the regular double commutant

Transport each operator to the conjugated boundaries. At an arbitrary
auxiliary boundary, first use its given double-conjugation isomorphism.
The simultaneous collar approximation proves that the resulting family
belongs to the double commutant. On an auxiliary boundary of the form
bar X the formula reduces to conjugation on overlaps, by uniqueness of
the strong limit.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B C : Obj}

/-- Transport at an arbitrary auxiliary boundary. -/
def conjugateFamily (leftFamily : bordisms.LeftFamily partitionFunction A B) :
    bordisms.LeftFamily partitionFunction (kets.bar A) (kets.bar B) :=
  fun X => antiTransport (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
    (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B) (leftFamily (kets.bar X))

theorem conjugateFamily_norm (leftFamily : bordisms.LeftFamily partitionFunction A B) (X : Obj) :
    ‖conjugateFamily symmetricLaws unitorLaws partitionFunction traceFolds leftFamily X‖ =
      ‖leftFamily (kets.bar X)‖ :=
  (antiTransport _ _).norm_map _

theorem conjugateFamily_tendsto (T : vNHom partitionFunction traceFolds A B) (X : Obj)
    (x : bordisms.HSHom partitionFunction X (kets.bar A)) :
    Tendsto (fun t => regularL partitionFunction traceFolds (conjugateApproximant symmetricLaws unitorLaws
      partitionFunction traceFolds T t) X x)
      (𝓝[>] 0) (𝓝 (conjugateFamily symmetricLaws unitorLaws partitionFunction traceFolds T.val X x)) := by
  obtain ⟨a, rfl⟩ := (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X
    A).surjective x
  rw [conjugateFamily, antiTransport_map]
  exact conjugateApproximant_tendsto symmetricLaws unitorLaws partitionFunction traceFolds T
    (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
    (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B)
      (auxiliaryConjugation_comp symmetricLaws unitorLaws partitionFunction traceFolds X) a

theorem conjugateFamily_inBicommutant {leftFamily : bordisms.LeftFamily partitionFunction A B}
    (ht : InBicommutant partitionFunction traceFolds leftFamily) :
    InBicommutant partitionFunction traceFolds (conjugateFamily symmetricLaws unitorLaws partitionFunction
      traceFolds leftFamily) := by
  let f : vNHom partitionFunction traceFolds A B := ⟨leftFamily, ht⟩
  refine inBicommutant_of_regular_limit partitionFunction traceFolds (conjugateApproximant symmetricLaws
    unitorLaws partitionFunction traceFolds f)
    ⟨‖f‖, fun X => ?_⟩ (conjugateFamily_tendsto symmetricLaws unitorLaws partitionFunction traceFolds f)
  rw [conjugateFamily_norm]
  exact vN_norm_apply_le partitionFunction traceFolds f _

def conjugateVn (T : vNHom partitionFunction traceFolds A B) :
    vNHom partitionFunction traceFolds (kets.bar A) (kets.bar B) :=
  ⟨conjugateFamily symmetricLaws unitorLaws partitionFunction traceFolds T.val,
    conjugateFamily_inBicommutant symmetricLaws unitorLaws partitionFunction traceFolds T.property⟩

theorem conjugateVn_aux (T : vNHom partitionFunction traceFolds A B) (X : Obj) :
    (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds T).val X =
      antiTransport (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
        (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B)
          (T.val (kets.bar X)) := rfl

/-- On every conjugated auxiliary space the formula uses only the
given conjugation of geometric kets. -/
theorem conjugateVn_apply (T : vNHom partitionFunction traceFolds A B) (X : Obj)
    (x : bordisms.HSHom partitionFunction X A) :
    (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds T).val (kets.bar X)
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A x) =
      hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B (T.val X x) := by
  apply tendsto_nhds_unique
    (conjugateFamily_tendsto symmetricLaws unitorLaws partitionFunction traceFolds T (kets.bar X)
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A x))
  exact conjugateApproximant_tendsto symmetricLaws unitorLaws partitionFunction traceFolds T (hsConjugation
    symmetricLaws unitorLaws partitionFunction traceFolds X A)
    (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B) (fun a b =>
      hsConjugation_comp symmetricLaws unitorLaws partitionFunction traceFolds a b) x

theorem conjugateVn_bar (T : vNHom partitionFunction traceFolds A B) (X : Obj) :
    (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds T).val (kets.bar X) =
      antiTransport (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
        (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B) (T.val X) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A).surjective x
  rw [antiTransport_map, conjugateVn_apply]

theorem conjugateVn_unique (T : vNHom partitionFunction traceFolds A B)
    (V : vNHom partitionFunction traceFolds (kets.bar A) (kets.bar B))
    (h : ∀ X x, V.val (kets.bar X) (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A x) =
      hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B (T.val X x)) :
    V = conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds T := by
  apply double_source_ext (cylinders := cylinders) partitionFunction traceFolds
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A A).surjective x
  rw [h, conjugateVn_apply]

theorem conjugateVn_regular (x : bordisms.HSHom partitionFunction A B) :
    conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (vNOfHS partitionFunction traceFolds x) =
      vNOfHS partitionFunction traceFolds (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds
        A B x) := by
  symm
  apply conjugateVn_unique symmetricLaws unitorLaws partitionFunction traceFolds
  intro X y
  exact (hsConjugation_comp symmetricLaws unitorLaws partitionFunction traceFolds x y).symm

theorem conjugateVn_ket (f : bordisms.Hom A B) :
    conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (vNOfHS partitionFunction traceFolds
      (bordisms.ket partitionFunction f)) =
      vNOfHS partitionFunction traceFolds (bordisms.ket partitionFunction (symmetricLaws.glue.conj f)) := by
  rw [conjugateVn_regular, hsConjugation_ket]

end Wormholes.TracePairingData.CBU
