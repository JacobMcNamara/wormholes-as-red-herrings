module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Transition functions with values in a group

The transition from chart i to chart j acts on the left. Its values
are specified only on the overlap. The total map used in the manifold
and bundle APIs is extended by the identity outside that domain.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open Set

variable {ι M G K : Type*} [Group G] [Group K] {U : ι → Set M}

@[ext] structure Cocycle (U : ι → Set M) (G : Type*) [Group G] where
  get : ∀ i j, ∀ x ∈ U i ∩ U j, G
  self : ∀ i x (hx : x ∈ U i), get i i x ⟨hx, hx⟩ = 1
  comp : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
    get j k x ⟨hj, hk⟩ * get i j x ⟨hi, hj⟩ = get i k x ⟨hi, hk⟩

namespace Cocycle

open scoped Classical

variable (cocycle : Cocycle U G)

def transition (i j : ι) (x : M) : G :=
  if hx : x ∈ U i ∩ U j then cocycle.get i j x hx else 1

theorem transition_eq (i j : ι) (x : M) (h : x ∈ U i ∩ U j) :
    cocycle.transition i j x = cocycle.get i j x h := by simp [transition, h]

theorem transition_self (i : ι) (x : M) (hx : x ∈ U i) :
    cocycle.transition i i x = 1 :=
  (cocycle.transition_eq i i x ⟨hx, hx⟩).trans (cocycle.self i x hx)

theorem transition_comp (i j k : ι) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    cocycle.transition j k x * cocycle.transition i j x = cocycle.transition i k x := by
  simp only [cocycle.transition_eq j k x ⟨hj, hk⟩, cocycle.transition_eq i j x ⟨hi, hj⟩,
    cocycle.transition_eq i k x ⟨hi, hk⟩, cocycle.comp i j k x hi hj hk]

def map (f : G →* K) : Cocycle U K where
  get i j x h := f (cocycle.get i j x h)
  self i x hx := by rw [cocycle.self i x hx, map_one]
  comp i j k x hi hj hk := by rw [← map_mul, cocycle.comp i j k x hi hj hk]

theorem transition_map (f : G →* K) (i j : ι) (x : M) :
    (cocycle.map f).transition i j x = f (cocycle.transition i j x) := by
  unfold transition
  split
  · rfl
  · exact (map_one f).symm

variable [TopologicalSpace M] [TopologicalSpace G] [ContinuousMul G]

/-- The principal bundle described in the chosen cover, with fiber
coordinates related by left multiplication. -/
def core (ho : ∀ i, IsOpen (U i)) (base : M → ι) (hb : ∀ x, x ∈ U (base x))
    (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (U i ∩ U j)) :
    FiberBundleCore ι M G where
  baseSet := U
  isOpen_baseSet := ho
  indexAt := base
  mem_baseSet_at := hb
  coordChange i j x v := cocycle.transition i j x * v
  coordChange_self i x hx v := by rw [cocycle.transition_self i x hx, one_mul]
  continuousOn_coordChange i j := by
    have hm : MapsTo (Prod.fst : M × G → M) ((U i ∩ U j) ×ˢ univ) (U i ∩ U j) :=
      fun _ h => h.1
    exact ((hc i j).comp continuous_fst.continuousOn hm).mul continuous_snd.continuousOn
  coordChange_comp i j k x hx v := by
    rw [← mul_assoc, cocycle.transition_comp i j k x hx.1.1 hx.1.2 hx.2]

end Cocycle

end Wormholes.PinPlus
