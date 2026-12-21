module

public import Wormholes.BUSumConjugation
public import Wormholes.BUDoubleConjugation
public import Wormholes.BUEntries

/-!
# Conjugation of morphisms between direct sums

Conjugating the operators ⟨⟨Ā | X⟩⟩ → ⟨⟨Ā | Y⟩⟩ gives a uniformly
bounded family of operators ⟨⟨A | X̄⟩⟩ → ⟨⟨A | Ȳ⟩⟩. Its matrix entries
are the conjugate morphisms in 𝒞_BU^vN, so the family defines a
morphism X̄ → Ȳ.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : BUSum.{w} bordisms partitionFunction traceFolds}

/-- A family of operators ⟨⟨A | X⟩⟩ → ⟨⟨A | Y⟩⟩ bounded uniformly in A. -/
def boundedSumFamily (f : ∀ A, X.overlapSpace A →L[ℂ] Y.overlapSpace A) {M : ℝ} (h : ∀ A, ‖f A‖ ≤ M) :
    BUSum.Family X Y :=
  show lp (fun A => X.overlapSpace A →L[ℂ] Y.overlapSpace A) (⊤ : ENNReal) from
    ⟨f, memℓp_infty ⟨M, by rintro _ ⟨A, rfl⟩; exact h A⟩⟩

theorem boundedSumFamily_apply (f : ∀ A, X.overlapSpace A →L[ℂ] Y.overlapSpace A) {M : ℝ} (h : ∀ A, ‖f A‖ ≤ M)
    (A : Obj) : boundedSumFamily f h A = f A := rfl

variable (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)

def barSumFamily (f : X ⟶ Y) : BUSum.Family (barSum kets X) (barSum kets Y) :=
  boundedSumFamily (M := ‖f‖) (fun A =>
    antiTransport (sumAuxiliary symmetricLaws unitorLaws X A) (sumAuxiliary symmetricLaws unitorLaws Y A)
      (f.val (kets.bar A)))
    (fun A => by rw [LinearIsometryEquiv.norm_map]; exact BUSum.norm_at_le f _)

/-- Compressing the transported family gives transport of the original entry. -/
theorem barSumFamily_matrix (f : X ⟶ Y) (i : X.Index) (j : Y.Index) :
    BUSum.matrix (barSumFamily symmetricLaws unitorLaws f) i j =
      (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (BUSum.entry f i j)).val := by
  funext A
  apply ContinuousLinearMap.ext
  intro x
  rw [BUSum.matrix_apply, barSumFamily, boundedSumFamily_apply, antiTransport_apply,
    sumAuxiliary_symm_single, sumAuxiliary_apply, conjugateVn_aux,
    antiTransport_apply, BUSum.entry_apply]

/-- Conjugation on arrows between arbitrary formal Hilbert sums. -/
def barSumMap (f : X ⟶ Y) : barSum kets X ⟶ barSum kets Y :=
  ⟨barSumFamily symmetricLaws unitorLaws f, (BUSum.mem_arrows_iff _).mpr (by
    intro i j
    rw [barSumFamily_matrix]
    exact (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (BUSum.entry f i j)).property)⟩

theorem barSumMap_at (f : X ⟶ Y) (A : Obj) :
    (barSumMap symmetricLaws unitorLaws f).val A =
      antiTransport (sumAuxiliary symmetricLaws unitorLaws X A) (sumAuxiliary symmetricLaws unitorLaws Y A)
        (f.val (kets.bar A)) := rfl

theorem barSumMap_entry (f : X ⟶ Y) (i : X.Index) (j : Y.Index) :
    BUSum.entry (barSumMap symmetricLaws unitorLaws f) i j = conjugateVn symmetricLaws unitorLaws
      partitionFunction traceFolds (BUSum.entry f i j) :=
  Subtype.ext (barSumFamily_matrix symmetricLaws unitorLaws f i j)

theorem barSumMap_id (X : BUSum.{w} bordisms partitionFunction traceFolds) :
    barSumMap symmetricLaws unitorLaws (𝟙 X) = 𝟙 (barSum kets X) := by
  apply BUSum.arrow_ext
  intro A x
  exact DFunLike.congr_fun (antiTransport_id (sumAuxiliary symmetricLaws unitorLaws X A)) x

theorem barSumMap_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    barSumMap symmetricLaws unitorLaws (f ≫ g) = barSumMap symmetricLaws unitorLaws f ≫
      barSumMap symmetricLaws unitorLaws g := by
  apply BUSum.arrow_ext
  intro A x
  exact DFunLike.congr_fun (antiTransport_comp (sumAuxiliary symmetricLaws unitorLaws X A)
    (sumAuxiliary symmetricLaws unitorLaws Y A)
    (sumAuxiliary symmetricLaws unitorLaws V A) (f.val (kets.bar A)) (g.val (kets.bar A))) x

theorem barSumMap_dagger (f : X ⟶ Y) :
    barSumMap symmetricLaws unitorLaws (BUSum.dagger f) = BUSum.dagger (barSumMap symmetricLaws unitorLaws
      f) := by
  apply BUSum.arrow_ext
  intro A x
  exact DFunLike.congr_fun (antiTransport_adjoint (sumAuxiliary symmetricLaws unitorLaws X A)
    (sumAuxiliary symmetricLaws unitorLaws Y A)
    (f.val (kets.bar A))) x

theorem barSumMap_add (f g : X ⟶ Y) :
    barSumMap symmetricLaws unitorLaws (f + g) = barSumMap symmetricLaws unitorLaws f +
      barSumMap symmetricLaws unitorLaws g := by
  apply BUSum.arrow_ext
  intro A x
  exact DFunLike.congr_fun (map_add (antiTransport (sumAuxiliary symmetricLaws unitorLaws X A)
    (sumAuxiliary symmetricLaws unitorLaws Y A)) (f.val (kets.bar A)) (g.val (kets.bar A))) x

theorem barSumMap_smul (c : ℂ) (f : X ⟶ Y) :
    barSumMap symmetricLaws unitorLaws (c • f) = star c • barSumMap symmetricLaws unitorLaws f := by
  apply BUSum.arrow_ext
  intro A x
  exact DFunLike.congr_fun (map_smulₛₗ (antiTransport (sumAuxiliary symmetricLaws unitorLaws X A)
    (sumAuxiliary symmetricLaws unitorLaws Y A)) c (f.val (kets.bar A))) x

end Wormholes.TracePairingData.CBU
