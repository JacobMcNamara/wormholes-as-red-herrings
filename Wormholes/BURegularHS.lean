module

public import Wormholes.BURegularSeries
public import Wormholes.BURegularNormSq
public import Wormholes.BUHalfERBridges
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Hilbert–Schmidt morphisms in the von Neumann completion (7.36)

For spatial 𝓧-manifolds A and B the regular representation
identifies 𝒞_BU^HS(A → B) with the morphisms f : A ⟶ B of the
von Neumann completion satisfying tr(f† ∘ f) < ∞.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

attribute [local irreducible] regularMap

include cylinders in
/-- If f represents x, then tr(f† ∘ f) = ‖x‖². -/
theorem hsNormSq_regularMap (traceFolds : bordisms.TraceFolds) (x : bordisms.HSHom partitionFunction A B) :
    hsNormSq cylinders (regularMap.{w} partitionFunction traceFolds A B x) = ENNReal.ofReal (‖x‖ ^ 2) := by
  obtain ⟨d⟩ := atomic cylinders (prepared.{w} partitionFunction traceFolds B)
  have h := HilbertSum.hasSum_norm_sq_of_orthogonal _ x
    (d.component_orthogonal cylinders (regularMap partitionFunction traceFolds A B x))
      (d.hasSum_component cylinders x)
  rw [d.hsNormSq_component cylinders, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => sq_nonneg _) h.summable, h.tsum_eq]

theorem hilbertSchmidt_iff_regular (f : prepared.{w} partitionFunction traceFolds A ⟶
    prepared.{w} partitionFunction traceFolds B) :
    IsHilbertSchmidt cylinders f ↔ ∃! x : bordisms.HSHom partitionFunction A B,
      regularMap.{w} partitionFunction traceFolds A B x = f := by
  constructor
  · intro hf
    obtain ⟨d⟩ := atomic cylinders (prepared.{w} partitionFunction traceFolds B)
    rw [IsHilbertSchmidt, d.hsNormSq_component cylinders] at hf
    let q := fun i : d.occurrences => i.val.component cylinders f
    have hp : Pairwise fun i j => inner ℂ (q i) (q j) = 0 :=
      fun i j => d.component_orthogonal cylinders f i j
    have hV := (TauCeti.orthogonalFamily_span_singleton_iff (𝕜 := ℂ) (v := q)).mpr hp
    have hs : Summable q := by
      refine (hV.summable_iff_norm_sq_summable
        (fun i => ⟨q i, Submodule.mem_span_singleton_self _⟩)).mpr ?_
      change Summable fun i => ‖q i‖ ^ 2
      simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using (ENNReal.summable_toReal hf)
    obtain ⟨x,hx⟩ := hs
    have he := d.regularMap_of_hasSum cylinders f hx
    exact ⟨x,he, fun y hy => regularMap_injective.{w} cylinders partitionFunction traceFolds A B
      (hy.trans he.symm)⟩
  · rintro ⟨x,rfl,_⟩
    rw [IsHilbertSchmidt, hsNormSq_regularMap]
    exact ENNReal.ofReal_ne_top

/-- The bijection with the Hilbert–Schmidt morphisms A ⟶ B. -/
def regularEquiv (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (A B : Obj) :
    bordisms.HSHom partitionFunction A B ≃ {f : prepared.{w} partitionFunction traceFolds A ⟶
      prepared.{w} partitionFunction traceFolds B // IsHilbertSchmidt cylinders f} :=
  (Equiv.ofInjective _ (regularMap_injective.{w} cylinders partitionFunction traceFolds A B)).trans
    (Equiv.subtypeEquivRight (fun f => by
      rw [hilbertSchmidt_iff_regular]
      exact ⟨fun ⟨x,hx⟩ => ⟨x,hx,fun y hy => regularMap_injective.{w} cylinders partitionFunction traceFolds A B
        (hy.trans hx.symm)⟩, fun h => h.exists⟩))

end Wormholes.TracePairingData.CBU
