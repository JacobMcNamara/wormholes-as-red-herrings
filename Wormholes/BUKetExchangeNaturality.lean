module

public import Wormholes.BUKetExchange
public import Wormholes.BUExchangeIntertwines

/-!
# The transpose of f is (f̄)† in 𝒞_BU^HS

To identify the transpose defined by exchange of the components
of |f⟩, compose f with a cylinder C_A(t) on the incoming side,
then consider C_B(t) on the outgoing side. Split each cylinder
in two and take the strong limit as t ↓ 0. Applying the formula
twice gives the double conjugate with its boundary identifications.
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

/-- For f ∶ A → B, the unique g ∶ B̄ → Ā with (ḡ)† equal to f under the identifications with the double conjugates. -/
def exchangeOutput (A B : Obj) : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction
    (kets.bar B) (kets.bar A) :=
  (doubleConjugationHS symmetricLaws partitionFunction A B).trans (daggerConjugate symmetricLaws unitorLaws
    partitionFunction traceFolds (kets.bar B) (kets.bar A)).symm

theorem daggerConjugate_exchangeOutput (g : bordisms.HSHom partitionFunction A B) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds _ _ (exchangeOutput symmetricLaws
      unitorLaws partitionFunction traceFolds A B g) =
      doubleConjugationHS symmetricLaws partitionFunction A B g :=
  (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds (kets.bar B)
    (kets.bar A)).apply_symm_apply _

theorem transposeHom_comp {V : Obj} (f : bordisms.HSHom partitionFunction C A)
    (g : bordisms.HSHom partitionFunction B V) (b : bordisms.HSHom partitionFunction A B) :
    transposeHom symmetricLaws partitionFunction C V (compose partitionFunction traceFolds _ _ _
      (compose partitionFunction traceFolds _ _ _ g b) f) =
      compose partitionFunction traceFolds _ _ _ (compose partitionFunction traceFolds _ _ _
        (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds C A f)
        (transposeHom symmetricLaws partitionFunction A B b)) (exchangeOutput symmetricLaws unitorLaws
          partitionFunction traceFolds B V g) := by
  apply (kets.ketHomUnitary partitionFunction _ _).injective
  rw [transposeHom_ketHomUnitary, ← ketHom_partial_comp_conjugate symmetricLaws unitorLaws partitionFunction
    traceFolds, exchangePair_intertwines symmetricLaws partitionFunction traceFolds,
    ← ketHom_partial_comp_conjugate symmetricLaws unitorLaws partitionFunction traceFolds (exchangeOutput
      symmetricLaws unitorLaws partitionFunction traceFolds B V g),
    daggerConjugate_exchangeOutput, transposeHom_ketHomUnitary]

theorem transposeHom_right (g : bordisms.HSHom partitionFunction A B) {t : ℝ} (ht : 0 < t) :
    transposeHom symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _ g
      (bordisms.ket partitionFunction (cylinders.cyl A t))) =
      compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (cylinders.cyl
        (kets.bar A) t)) (exchangeOutput symmetricLaws unitorLaws partitionFunction traceFolds A B g) := by
  have hq := half_pos ht
  have he := transposeHom_comp symmetricLaws unitorLaws partitionFunction traceFolds (bordisms.ket
    partitionFunction (cylinders.cyl A (t/2))) g (bordisms.ket partitionFunction (cylinders.cyl A (t/2)))
  rw [daggerConjugate_cylinder symmetricLaws unitorLaws partitionFunction traceFolds A hq,
    transposeHom_cylinder symmetricLaws partitionFunction A hq,
    compose_assoc partitionFunction traceFolds g, compose_ket, compose_ket, ← cylinders.add A _ _ hq hq,
    ← cylinders.add (kets.bar A) _ _ hq hq, add_halves] at he
  exact he

theorem transposeHom_eq_output (g : bordisms.HSHom partitionFunction A B) :
    transposeHom symmetricLaws partitionFunction A B g = exchangeOutput symmetricLaws unitorLaws
      partitionFunction traceFolds A B g := by
  apply tendsto_nhds_unique (((transposeHom symmetricLaws partitionFunction A B).continuous.tendsto _).comp
    (right_cylinder_strong partitionFunction traceFolds cylinders A B g))
  apply (left_cylinder_strong partitionFunction traceFolds cylinders (kets.bar B) (kets.bar A)
    (exchangeOutput symmetricLaws unitorLaws partitionFunction traceFolds A B g)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (transposeHom_right symmetricLaws unitorLaws partitionFunction traceFolds g ht).symm

theorem transposeHom_left (f : bordisms.HSHom partitionFunction A B) {t : ℝ} (ht : 0 < t) :
    transposeHom symmetricLaws partitionFunction A B (compose partitionFunction traceFolds _ _ _
      (bordisms.ket partitionFunction (cylinders.cyl B t)) f) =
      compose partitionFunction traceFolds _ _ _ (daggerConjugate symmetricLaws unitorLaws partitionFunction
        traceFolds A B f) (bordisms.ket partitionFunction (cylinders.cyl (kets.bar B) t)) := by
  have hq := half_pos ht
  have he := transposeHom_comp symmetricLaws unitorLaws partitionFunction traceFolds f (bordisms.ket
    partitionFunction (cylinders.cyl B (t/2))) (bordisms.ket partitionFunction (cylinders.cyl B (t/2)))
  rw [← transposeHom_eq_output symmetricLaws unitorLaws partitionFunction traceFolds,
    transposeHom_cylinder symmetricLaws partitionFunction B hq,
    compose_assoc partitionFunction traceFolds (daggerConjugate symmetricLaws unitorLaws partitionFunction
      traceFolds A B f), compose_ket, compose_ket,
    ← cylinders.add B _ _ hq hq, ← cylinders.add (kets.bar B) _ _ hq hq, add_halves] at he
  exact he

/-- The transpose obtained from the exchange in Appendix A equals (f̄)† for every Hilbert–Schmidt morphism f ∶ A → B. -/
theorem transposeHom_eq_daggerConjugate (f : bordisms.HSHom partitionFunction A B) :
    transposeHom symmetricLaws partitionFunction A B f = daggerConjugate symmetricLaws unitorLaws
      partitionFunction traceFolds A B f := by
  apply tendsto_nhds_unique (((transposeHom symmetricLaws partitionFunction A B).continuous.tendsto _).comp
    (left_cylinder_strong partitionFunction traceFolds cylinders A B f))
  apply (right_cylinder_strong partitionFunction traceFolds cylinders (kets.bar B) (kets.bar A)
    (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A B f)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (transposeHom_left symmetricLaws unitorLaws partitionFunction traceFolds f ht).symm

theorem daggerConjugate_twice (f : bordisms.HSHom partitionFunction A B) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds (kets.bar B) (kets.bar A)
      (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A B f) =
      doubleConjugationHS symmetricLaws partitionFunction A B f := by
  rw [← transposeHom_eq_daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds f,
    transposeHom_eq_output symmetricLaws unitorLaws partitionFunction traceFolds,
    daggerConjugate_exchangeOutput]

/-- Conjugation twice acts by the identifications of A and B with their double conjugates. -/
theorem hsConjugation_twice (f : bordisms.HSHom partitionFunction A B) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds (kets.bar A) (kets.bar B)
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B f) =
      doubleConjugationHS symmetricLaws partitionFunction A B f := by
  simp only [hsConjugation, LinearIsometryEquiv.trans_apply, daggerConjugate_dagger,
    bordisms.dagger_invol, daggerConjugate_twice]

end Wormholes.TracePairingData.CBU
