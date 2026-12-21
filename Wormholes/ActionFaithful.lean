module

public import Wormholes.HomRealization

/-!
# Faithfulness on the Hilbert space of morphisms

If a morphism acts as zero, its ket pairs to zero with every pure tensor
by the matrix coefficient identity. Density and the isometry on kets
then imply that the morphism is zero. In particular a finite linear
combination of Euclidean evolution operators vanishes exactly when the
corresponding combination of bordisms has norm zero in the trace pairing.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution.HomKetData

universe h hb e

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders} {A B : Obj}
  (P : HomKetData.{h,hb,e} evolution A B)

/-- A completed hom vector acts as zero exactly when it is the zero vector. -/
@[simp]
theorem action_eq_zero_iff (t : bordisms.HSHom partitionFunction A B) : P.action t = 0 ↔ t = 0 := by
  constructor
  · intro ht
    have hk : P.ketEmbedding t = 0 := by
      apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr P.pure_dense).eq_zero_of_inner_right ℂ
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, z, rfl⟩ := hv
        have hc := P.action_matrix_coeff t (P.conj.symm z) y
        simpa [ht] using hc.symm
      | zero => simp
      | add v w hv hw ihv ihw => simp [inner_add_left, ihv, ihw]
      | smul a v hv ih => simp [inner_smul_left, ih]
    apply P.ketEmbedding.injective
    simpa using hk
  · rintro rfl
    exact map_zero P.action

/-- The extended operator action is faithful on the completed Hilbert hom space. -/
theorem action_injective : Function.Injective P.action := by
  intro t s hts
  apply sub_eq_zero.mp
  apply (P.action_eq_zero_iff (t - s)).mp
  simp [hts]

/-- Finite superpositions act as zero exactly when they are null in the
universal reflection-positive Gram form. -/
theorem formalAction_eq_zero_iff (c : bordisms.Hom A B →₀ ℂ) :
    P.formalAction c = 0 ↔ (bordisms.homKernel partitionFunction A B).pairing c c = 0 := by
  rw [← P.action_embed, P.action_eq_zero_iff, PositiveKernel.embed_eq_zero_iff]

/-- The same null criterion expanded directly in the closed-manifold amplitudes. -/
theorem formalAction_eq_zero_iff_gram_sum (c : bordisms.Hom A B →₀ ℂ) :
    P.formalAction c = 0 ↔
      c.sum (fun f a => c.sum fun g b => star a * b * partitionFunction.ζ (bordisms.tracePairing f g)) = 0 := by
  simpa [PositiveKernel.pairing, bordisms.homKernel_value] using P.formalAction_eq_zero_iff c

/-- Two finite operator superpositions agree exactly when their difference is null. -/
theorem formalAction_eq_iff (c d : bordisms.Hom A B →₀ ℂ) :
    P.formalAction c = P.formalAction d ↔
      (bordisms.homKernel partitionFunction A B).pairing (c - d) (c - d) = 0 := by
  rw [← P.formalAction_eq_zero_iff, map_sub, sub_eq_zero]

end Wormholes.TracePairingData.EuclideanEvolution.HomKetData
