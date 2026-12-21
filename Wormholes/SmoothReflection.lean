module

public import Wormholes.SmoothOverlap

/-!
# Reflection positivity for all geometric overlaps built by marked identifications
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

open PinPair
open scoped ComplexOrder
universe u v w
namespace Preparation

variable {α : Type w} [Finite α] {ι : Type*}
    (P : ι → Preparation.{u,v,w} α) (Z : ι → ι → Space.{u,v,w} (DoubleNames α))
    (hz : ∀ i j, Overlap (P i) (P j) (Z i j))

def gramMatrix : Matrix ι ι ℂ := Matrix.of (fun i j => closedValue (Z i j).π)

include hz

theorem gram_matrix :
    gramMatrix Z =
      Matrix.vecMulVec (star (fun i => ((P i).phase : ℂ))) (fun i => ((P i).phase : ℂ)) := by
  ext i j
  change closedValue (Z i j).π = star ((P i).phase : ℂ) * ((P j).phase : ℂ)
  rw [(hz i j).phase_mul,star_intCast]

theorem posSemidef : (gramMatrix Z).PosSemidef := by
  rw [gram_matrix P Z hz]
  exact Matrix.posSemidef_vecMulVec_star_self _

/-- The coefficient form of reflection positivity, with all closed
components of the overlaps counted. No finiteness of the indexing type is needed. -/
theorem reflection_identity (s : Finset ι) (z : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * z j * closedValue (Z i j).π) =
      star (∑ i ∈ s, z i * (P i).phase) * (∑ j ∈ s, z j * (P j).phase) := by
  rw [star_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hz i j).phase_mul,star_mul,star_intCast]
  ring

theorem reflection_positive (s : Finset ι) (z : ι → ℂ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, star (z i) * z j * closedValue (Z i j).π := by
  rw [reflection_identity P Z hz s z]
  exact star_mul_self_nonneg _

end Preparation

end Wormholes.SmoothOne
