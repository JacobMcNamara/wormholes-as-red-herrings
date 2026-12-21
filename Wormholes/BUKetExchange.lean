module

public import Wormholes.BUExchangeSquare
public import Wormholes.BUOverlapConjugation

/-!
# Transposition on 𝒞_BU^HS(A → B) by the exchange of Appendix A

Use (3.31) to pass to kets with boundary B ⊔ Ā. Apply
`exchangePair` and use (3.31) in reverse. The result is a
Hilbert–Schmidt morphism B̄ → Ā. On C_A(t) the operation gives
C_{Ā}(t). We also prove a composition identity on completed
morphisms and that the cylinder states detect equality.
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

def transposeHom (A B : Obj) : bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction
    (kets.bar B) (kets.bar A) :=
  ((kets.ketHomUnitary partitionFunction A B).trans
    (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (exchangePair boundaryOps A
      B))).trans
      (kets.ketHomUnitary partitionFunction (kets.bar B) (kets.bar A)).symm

theorem transposeHom_ketHomUnitary (x : bordisms.HSHom partitionFunction A B) :
    kets.ketHomUnitary partitionFunction _ _ (transposeHom symmetricLaws partitionFunction A B x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (exchangePair boundaryOps A B)
        (kets.ketHomUnitary partitionFunction A B x) :=
  (kets.ketHomUnitary partitionFunction _ _).apply_symm_apply _

theorem transposeHom_cylinder (A : Obj) {t : ℝ} (ht : 0 < t) :
    transposeHom symmetricLaws partitionFunction A A (bordisms.ket partitionFunction (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (cylinders.cyl (kets.bar A) t) := by
  apply (kets.ketHomUnitary partitionFunction _ _).injective
  rw [transposeHom_ketHomUnitary, kets.ketHomUnitary_ket, symmetricLaws.ketBoundaryIsos.postUnitary_ket,
    kets.ketHomUnitary_ket,
    exchangePair_cylinder symmetricLaws.glue A ht]

theorem daggerConjugate_cylinder (A : Obj) {t : ℝ} (ht : 0 < t) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A A (bordisms.ket partitionFunction
      (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (cylinders.cyl (kets.bar A) t) := by
  rw [daggerConjugate_ket, symmetricLaws.glue.cylinder A t ht, cylinders.self _ _ ht]

theorem ketHom_partial_comp_conjugate {V : Obj} (f : bordisms.HSHom partitionFunction C A)
    (g : bordisms.HSHom partitionFunction B V) (b : bordisms.HSHom partitionFunction A B) :
    compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _ g
      (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds C A f))
      (kets.ketHomUnitary partitionFunction A B b) =
      kets.ketHomUnitary partitionFunction C V (compose partitionFunction traceFolds _ _ _
        (compose partitionFunction traceFolds _ _ _ g b) f) := by
  induction f using (bordisms.homKernel partitionFunction C A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a c ha hc => simp only [map_add, add_apply, ha, hc]
  | hsmul r a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    rw [daggerConjugate_ket, ketHom_partial_comp_pre symmetricLaws partitionFunction traceFolds]

include symmetricLaws unitorLaws in
/-- If C_A(t) ⊔ x and C_A(t) ⊔ y act alike on |C_A(t)⟩ for
all t > 0, then x = y as Hilbert–Schmidt morphisms Ā → B̄. -/
theorem ketHom_ext {x y : bordisms.HSHom partitionFunction (kets.bar A) (kets.bar B)}
    (h : ∀ t, 0 < t →
      compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _
        (bordisms.ket partitionFunction (cylinders.cyl A t)) x)
        (kets.ketHomUnitary partitionFunction A A (bordisms.ket partitionFunction (cylinders.cyl A t))) =
      compose partitionFunction traceFolds _ _ _ (disjointUnion.tensor partitionFunction _ _ _ _
        (bordisms.ket partitionFunction (cylinders.cyl A t)) y)
        (kets.ketHomUnitary partitionFunction A A (bordisms.ket partitionFunction (cylinders.cyl A t)))) :
          x = y := by
  obtain ⟨f, rfl⟩ := (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds B A).surjective x
  obtain ⟨g, rfl⟩ := (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds B A).surjective y
  apply congrArg (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds B A)
  apply tendsto_nhds_unique (left_cylinder_strong partitionFunction traceFolds cylinders B A f)
  apply (left_cylinder_strong partitionFunction traceFolds cylinders B A g).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hq : 0 < t / 2 := half_pos ht
  have he := h (t / 2) hq
  rw [ketHom_partial_comp_conjugate, ketHom_partial_comp_conjugate, compose_ket,
    ← cylinders.add A _ _ hq hq, add_halves] at he
  exact (kets.ketHomUnitary partitionFunction _ _).injective he.symm

end Wormholes.TracePairingData.CBU
